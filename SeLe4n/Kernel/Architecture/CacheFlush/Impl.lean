-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.CacheFlush.Spec

/-!
# Cache maintenance invocations as compiled (WS-SX SX77.1)

Each flush split as the dispatcher runs it (`RefusalCarrying.ofCheckedExact`):
its checks, read before any write (`…AdmittedAt`); its write once admitted
(`…PerformAt`), the identity on a page the address space does not map; and
its refusal, read in place (`…RefusalAt`).  Each follows its specification's
order check for check, so `Refinement` proves the three are it.  The refusals
are built where they are returned, never as shared constants.

The address space's checks and both writes are out of line, one copy each
that the four invocations of a kind share (they take words and return a
`Bool` or the state, so the call builds nothing).  The frame's checks are
inlined and read the capability's mapping words (`mapped`, `mapAsid`,
`mapVaddr`), never its `Option` view, which would be built from them; and every refusal is inlined into its arm, so a refusal with
a payload builds no error (`dispatchOperandCheckedKW`).
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- **An address-space flush's checks**: every check of `vspaceFlush` passes,
or the page `start` lies in is unmapped (which succeeds with nothing done). -/
@[noinline] def vspaceFlushAdmittedAt (op : CacheFlushOp) (rootId : SeLe4n.ObjId)
    (start stop : UInt64) (st : SystemState) : Bool :=
  if stop ≤ start then false
  else if stop > cacheFlushUserTop then false
  else
    match st.getVSpaceRoot? rootId with
    | none => false
    | some root =>
      if root.asid = SeLe4n.ASID.invalid then false
      else
        match resolveAsidRoot st root.asid with
        | none => false
        | some (found, _) =>
          if found ≠ rootId then false
          else
            let base := start &&& ~~~cacheFlushPageMask
            match leafTranslationAt? st rootId (SeLe4n.VAddr.ofWord base) with
            | none => true
            | some (_, perms) =>
              if base ≠ ((stop - 1) &&& ~~~cacheFlushPageMask) then false
              else if !perms.cacheable then false
              else if op.dataWrite && !perms.write then false
              else true

/-- **An admitted address-space flush's write**: the maintenance on the mapped
page, or nothing on an unmapped one.  The identity when the checks refuse. -/
@[noinline] def vspaceFlushPerformAt (op : CacheFlushOp) (rootId : SeLe4n.ObjId)
    (start stop : UInt64) (st : SystemState) : SystemState :=
  match leafTranslationAt? st rootId (SeLe4n.VAddr.ofWord (start &&& ~~~cacheFlushPageMask)) with
  | none => st
  | some (page, _) => cacheFlushEffect op page (start &&& cacheFlushPageMask) (stop - start) st

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The refusal an address-space flush answers**, in `vspaceFlush`'s order
(`illegalState` on an admitted state, which no caller reads). -/
@[inline] def vspaceFlushRefusalAt (op : CacheFlushOp) (rootId : SeLe4n.ObjId)
    (start stop : UInt64) (st : SystemState) : KernelError :=
  if stop ≤ start then .invalidArgument 1
  else if stop > cacheFlushUserTop then .illegalState
  else
    match st.getVSpaceRoot? rootId with
    | none => .invalidCapability 0
    | some root =>
      if root.asid = SeLe4n.ASID.invalid then .invalidCapability 0
      else
        match resolveAsidRoot st root.asid with
        | none => .failedLookup false .invalidRoot
        | some (found, _) =>
          if found ≠ rootId then .invalidCapability 0
          else
            let base := start &&& ~~~cacheFlushPageMask
            match leafTranslationAt? st rootId (SeLe4n.VAddr.ofWord base) with
            | none => .illegalState
            | some (_, perms) =>
              if base ≠ ((stop - 1) &&& ~~~cacheFlushPageMask) then
                .rangeError start (base + cacheFlushPageMask)
              else if !perms.cacheable then .illegalState
              else if op.dataWrite && !perms.write then .illegalState
              else .illegalState

/-- **A frame flush's checks**: every check of `pageFlush` passes. -/
@[inline] def pageFlushAdmittedAt (op : CacheFlushOp) (frameId : SeLe4n.ObjId)
    (cap : Capability) (start stop : UInt64) (st : SystemState) : Bool :=
  if !cap.mapped then false
  else
    match resolveAsidRoot st cap.mapAsid with
    | none => false
    | some (rootId, _) =>
      if stop ≤ start then false
      else if start > cacheFlushPageMask || stop > cacheFlushPageMask + 1 then false
      else
        match st.getFrame? frameId with
        | none => false
        | some f =>
          match leafTranslationAt? st rootId cap.mapVaddr with
          | none => false
          | some (page, perms) =>
            if page ≠ f.base then false
            else if !perms.cacheable then false
            else if op.dataWrite && !perms.write then false
            else true

/-- **An admitted frame flush's write**: the maintenance on the frame's page.
The identity when the checks refuse. -/
@[noinline] def pageFlushPerformAt (op : CacheFlushOp) (frameId : SeLe4n.ObjId)
    (start stop : UInt64) (st : SystemState) : SystemState :=
  match st.getFrame? frameId with
  | none => st
  | some f => cacheFlushEffect op f.base start (stop - start) st

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The refusal a frame flush answers**, in `pageFlush`'s order
(`illegalState` on an admitted state, which no caller reads). -/
@[inline] def pageFlushRefusalAt (op : CacheFlushOp) (frameId : SeLe4n.ObjId)
    (cap : Capability) (start stop : UInt64) (st : SystemState) : KernelError :=
  if !cap.mapped then .illegalState
  else
    match resolveAsidRoot st cap.mapAsid with
    | none => .failedLookup false .invalidRoot
    | some (rootId, _) =>
      if stop ≤ start then .invalidArgument 1
      else if start > cacheFlushPageMask || stop > cacheFlushPageMask + 1 then
        .invalidArgument 0
      else
        match st.getFrame? frameId with
        | none => .invalidCapability 0
        | some f =>
          match leafTranslationAt? st rootId cap.mapVaddr with
          | none => .invalidCapability 0
          | some (page, perms) =>
            if page ≠ f.base then .invalidCapability 0
            else if !perms.cacheable then .illegalState
            else if op.dataWrite && !perms.write then .illegalState
            else .illegalState

end SeLe4n.Kernel.Architecture
