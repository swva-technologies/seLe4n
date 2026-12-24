-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Platform.Boot.RootServer
import SeLe4n.Kernel.TableRecordLifecycle

/-!
# The root server's stage records its tables

WS-SX SX53.3 part 3.2: the boot's root-server stage (`installRootServer`)
installs the level-1 to level-3 tables on the walk to the IPC buffer, each
recorded at the position the walk finds it at (`rootServerTable`,
`rootServerVSpace_walk`), as seL4's `create_it_pt_cap` installs the initial
thread's tables.  So the stage keeps every table a walk finds recorded there
(`installRootServer_preserves_tableRefsRecorded`).
-/

namespace SeLe4n.Platform.Boot

open SeLe4n.Model
open SeLe4n.Model.Builder
open SeLe4n.Kernel
open SeLe4n.Kernel.Architecture

/-- What the stage stores, when it runs: its objects over the state's. -/
theorem installRootServer_objects_when_run (config : PlatformConfig) (ist : IntermediateState) :
    (installRootServer config ist).state.objects = ist.state.objects ∨
    ∃ (r : RootServerReservation) (t : TCB) (cn : CNode) (vs : VSpaceRoot),
      ist.state.objects[r.thread.toObjId]? = some (.tcb t) ∧
      ist.state.objects[t.cspaceRoot]? = some (.cnode cn) ∧
      ist.state.objects[t.vspaceRoot]? = some (.vspaceRoot vs) ∧
      rootServerInstallable ist.state r t cn vs = true ∧
      ∀ k, (installRootServer config ist).state.objects[k]? =
        rootServerObjects r t cn vs (fun k => ist.state.objects[k]?) k := by
  unfold installRootServer
  split
  · exact .inl rfl
  · next r _ =>
    rcases installRootServerAt_cases r ist with e | ⟨t, cn, vs, hT, hC, hV, hI, e⟩
    · rw [e]; exact .inl rfl
    · refine .inr ⟨r, t, cn, vs, hT, hC, hV, hI, fun k => ?_⟩
      rw [e, recordBootPhysicalWrites_objects, createEntries_rootServerEntries_objects hT hC hV hI]

/-- **The root server's stage keeps every table a walk finds recorded**: its
address space's walks find the three tables it records there, every other walk
the table it found, which the stage does not write. -/
theorem installRootServer_preserves_tableRefsRecorded (config : PlatformConfig)
    (ist : IntermediateState) (hR : tableRefsRecorded ist.state) :
    tableRefsRecorded (installRootServer config ist).state := by
  rcases installRootServer_objects_when_run config ist with hO | ⟨r, t, cn, vs, hT, hCn, hV, hI, hObj⟩
  · exact tableRefsRecorded_of_objects hO hR
  · exact rootServerObjects_tableRefsRecorded hT hCn hV hI hObj hR

end SeLe4n.Platform.Boot
