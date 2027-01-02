# WS-UC — Untyped-backed object cells

> **Workstream**: WS-UC (a carved object's cells in its untyped's memory).
> **Status**: **ACTIVE** — registered at `v0.37.1`; UC1–UC5 landed
> (`v0.37.2`–`v0.37.18`); UC6 landed at `v0.37.207`; UC7 landed at
> `v0.37.216`; UC8.1 and UC8.2's first part landed together at
> `v0.37.222`, UC8.2's second part at `v0.37.227`; UC8.3–UC12 to come.
> **Baseline**: refreshed against `v0.37.202` (`3b142a8`). Every `file:line`
> and reading below was re-read there. Each row re-measures its own cells and
> citations as its first step (the owner's rule, 2026-12-06).
> **Closes**: the `docs/REGISTERED_DEBT.md` rows "Only the retype checks the
> kernel heap's capacity…" and "A refused retype tells its caller one bit
> about the kernel heap…" (UC10), and "The zero fill of a carved CNode" (UC8).
> **Rows**: numbered in the order they are implemented; a row consumes only
> lower-numbered rows. UC6 and UC7 may run beside each other (§5); every
> other pair runs in order.
> **Decisions**: §3. D1, D3, D4 and D7 decided; D2, D5, D6, D8 default taken.

## 1. The problem

A carve puts every cell it builds in the kernel's Lean heap, one 64 MiB arena
(`LEAN_HEAP_SIZE`, `rust/sele4n-hal/link.ld:33`) that halts when it is full
(`heap_halt`, `rust/sele4n-hal/src/lean_heap.rs:1422`). So the retype checks
the heap's free bytes before it writes anything (`CarveRequest.heapAdmitted`,
`SeLe4n/Kernel/Lifecycle/Operations/ScrubAndUntyped.lean:1478`), against
stated per-kind constants (`retypeHeapReserveBytes` … `carvedVSpaceRootHeapBytes`,
`:1329-1392`). The constants are not derived from the compiled layouts, the
check is not seL4's, and its one bit is an accepted covert channel
(`acceptedCovertChannel_heapAdmission`,
`SeLe4n/Kernel/InformationFlow/CovertChannelPerCore.lean:666`).

seL4 charges a retype to the untyped it carves from. `decodeUntypedInvocation`
(`src/object/untyped.c`) aligns the free index to the object size and answers
`seL4_NotEnoughMemory` when `(untypedFreeBytes >> objectSize) < nodeWindow`;
the object then lives in that memory. This workstream does the same: a carved
object's cells live in its untyped's region, a carve costs its region's bytes
by construction, and the heap check retires.

The no-allocation census (`SeLe4n.Testing.NoAllocationCensus`) pins the carve's
cells like any other site; 98 of its sites on `v0.37.202` leave the pin in
this workstream's rows (§6).

**What stays a Rust fact.** No Lean theorem can say where a cell lives. The
model keeps proving the carve's result. Containment (the cells are in the
range, and none outlives it) is enforced by the region allocator's live counts,
read wherever bytes are handed out again. UC8 records this limit in
`docs/CLAIM_EVIDENCE_INDEX.md`.

## 2. Facts the rows rest on

Each fact is stated once, here, and the rows cite it by its letter.

- **F1. The carve is pure and runs in one step.** The syscall entry reads the
  heap's free bytes before the atomic step (`ffiKernelHeapFreeBytes`,
  `SeLe4n/Kernel/SyscallDispatchEntry.lean:1003`) and runs the carve inside
  `modifyGetKernelState`. So no `IO` bracket can name the untyped to the
  allocator, and a context word around the whole step would route other cells
  into the region too. The carve therefore runs its builder through a pure
  extern that sets **this core's** allocation context only around the object's
  own construction (UC5's `region::enter_context`,
  `rust/sele4n-hal/src/region/mod.rs:772`; the heap's two allocation entries
  already consult it, `lean_heap.rs:1187,1215`).
- **F2. What a carve builds.** The compiled carve builds the object in one
  out-of-line function (`CarveRequest.objectW`,
  `SeLe4n/Kernel/Lifecycle/Operations/RetypePerform.lean:278`), whose arms call
  the per-kind builders (`carvedTcb`, `carvedCNodeImpl`,
  `ScrubAndUntyped.lean:964,1010`; `untypedNextPageTable`,
  `untypedNextVSpaceRoot`; `Reply.empty`, `SchedContext.empty`;
  `TableEntries.fresh`, `SeLe4n/Model/TableEntries.lean`) and
  `KernelObject.unshareFresh`. It stores the object through the object store,
  an array indexed by id (`SeLe4n/Model/ObjectStore.lean`, since `v0.37.145`),
  whose only new cell is the slot's `some` (`storeObjectImpl`,
  `SeLe4n/Model/State.lean`). An untyped keeps no child records (the census of
  §6 has no row for one).
- **F3. The pins.** `scripts/qemu_exerciser_lib.sh:354-360` pins each carve's
  cells and bytes (`carve_cells`, §6). Every kind the decode accepts has a
  pinned carve and a pinned delete (UC1's derived coverage, twelve kinds with
  the ASID pool and a second untyped size).
- **F4. Ranges are owned by address.** A carve through a capability with no
  derivation child starts at 0 (`retypeFreeIndex`, `ScrubAndUntyped.lean:480`),
  which is the reset; it is refused while an object of the untyped's id range
  has outlived its last capability (`retypeResetAdmitted`, `:500`, over
  `strandedAt`, `SeLe4n/Model/ObjIdPool.lean:742`). These rules hold beside the
  sole-carver and non-overlap invariants (`SeLe4n/Kernel/Lifecycle/Invariant.lean`).
- **F5. How a cell can outlive its range.** Lean's reset/reuse puts a
  constructor into a dead cell of the same size. UC4 removed every reuse,
  sharing and relocation site it found; the Robin Hood relocation and the
  frozen snapshot that F5 also listed are deleted (`v0.37.197`, `v0.37.198`).
  What is left is any reuse a later change adds, which UC11's lifetime
  evidence and UC5's backstop catch.
- **F6. User pages are zeroed at their carve (until UC8.2).** The carve zeroes a frame
  (`PhysicalWrite.zeroPage` → `apply_physical_write`,
  `rust/sele4n-hal/src/user_translation.rs:354`). A RAM frame maps only as
  Normal write-back (`frameMappingAdmissible`, `SeLe4n/Kernel/API.lean:4814`).
  A device untyped backs only frames and child untypeds (`deviceBackable`,
  `SeLe4n/Model/Object/Structures.lean:3874`).
- **F7. Object ids are bounded at boot.** Each label owns a fixed range of ids
  and a retype draws the next free one (`ObjIdPool`, `ObjIdPool.lean:149`);
  every id lies below `maxObjects` = 65536 (`State.lean:2738`), and the boot
  builds the store at `bootTableCapacity` = 2^17 (`State.lean:2256,2373`). So
  a kernel write never grows the store (`insert_eq_insertNoResize_of_room`),
  but the compiled insert still carries the growing branch
  (`ObjectStore.insert`, `ObjectStore.lean:461`), and the census counts it.

## 3. Decisions

- **D1. Where the records of page kinds live.** *Decided by the owner
  (2026-12-26); amended by the owner on 2026-12-29 (Eastern).* A frame's or a child untyped's range is user memory, so its
  record (64 B today) cannot live in it. A page table's and a VSpace root's
  records are larger than their 4 KiB objects: each holds an 8 KiB entry array
  (`TableEntries`, 512 entries of a descriptor and a second word), and the
  descriptors are written a second time into the walked page. An ASID pool
  is one word per entry (4 KiB) plus its headers. **Decided:** **a table
  carries its record in its own range, and its descriptors once**: the entry
  array splits into a page-aligned descriptor array, which is the page the
  MMU walks, and a side array of second words, so a map writes its
  descriptor once and the table's descriptor mirror writes retire. A page
  table and a VSpace root are 16 KiB objects, an ASID pool 8 KiB. This needs
  the descriptor array never shared (a copy would leave the hardware on the
  old page), proved by the copy-if-shared uniqueness analysis and checked at
  run time by the array's address equalling the table's page. **Frame and
  child-untyped records go in one record table reserved at boot** (the
  amendment): one place of `recordPlaceBytes` (64 B) per object id,
  `maxObjects` places and a state word each, reserved below the root server as
  the region map is (D4), its size derived from those two figures and nothing
  else. RAM and device untypeds are served alike, and no byte of an untyped
  holds a record, so seL4's exact fills hold: a 4 KiB untyped retypes into one
  frame, a `2^n` untyped into two halves, which Odo's grant specification
  relies on. The decision of 2026-12-26 put the records in a metadata page per
  untyped, carved from its free index, with a boot pool for device untypeds;
  that page broke both fills wherever it sat, and it is withdrawn. The table
  costs `maxObjects` × 64 B whatever the untypeds hold; UC13 measures packing
  the two records into words, which would shrink it. The alternative not taken
  kept the tables at seL4's 4 KiB in the ABI and put every page-kind record in
  per-untyped metadata ranges.
- **D2. A reset or a zero over live cells.** *Default taken.* The rows make
  this unreachable by construction: own cells only (UC4), no store structure in
  a window (UC6), and only the object's own construction inside the context
  (UC8). The allocator halts only as a backstop (UC5), supported by UC11's
  lifetime evidence. No Lean-visible quiescence word is added.
- **D3. The bookkeeping tables are erased ghosts.** *Done* (UC2).
- **D4. Boot pays for fixed structures.** *Decided.* The object store is built
  at boot at `bootTableCapacity` (UC3) and `maxObjects` stays 65536. The region
  map takes one byte per 512 B granule of the RAM the untypeds cover, reserved
  from the top of each RAM extension, never from the kernel heap
  (`SeLe4n/Platform/Boot/RegionMapReservation.lean`; about 2 MiB per GiB; boot
  census, CHANGELOG `v0.37.18`). The store's capacity was chosen for the Robin
  Hood table's 75% load; an array store needs `maxObjects` slots plus one, and
  UC6 measures whether to shrink it.
- **D5. Object sizes are ABI-visible, owned once, and larger than seL4's where
  the footprint is.** *Default taken.* `objectTypeAllocSize`
  (`ScrubAndUntyped.lean:43`) is the one owning definition; `rust/sele4n-abi`
  and the spec take the sizes from it (UC7). §6 gives each kind's size at
  `v0.37.202`.
  With D7's 512 B minimum, an endpoint, a notification, a reply and a small
  scheduling context each cost 512 B of their untyped against seL4's 16–128 B.
  The alternative measured for the owner (D100 of the ABI fidelity plan) packs
  small objects into a slab range per untyped, each charged its footprint.
  D7 stands unless the owner reopens it; the slab would change UC7 and UC9
  only.
- **D6. The heap-capacity row closes whole on the exerciser reading** (UC10),
  its second half ("every other heap growth": a mapping's table entry, a
  derivation record) staying a gate reading, not a theorem. *Default taken.*
- **D7. One region-map byte per 512 B granule, and a range is at least
  512 B.** *Decided by the owner* (`v0.37.18`). The map is kept outside every
  range, and nothing in a range's bytes decides which range an address is in.
- **D8. The census and region cells.** *Default taken.* The carve's builder
  becomes an `@[export]` that only the region extern calls (UC8). The census
  gives its sites a non-failing class, `regionCell`, reported beside
  copy-if-shared, only when no kernel entry reaches the builder other than
  through that extern; a builder reached any other way fails as today. The
  QEMU reading (the carve reads 0 heap cells, and its region cells equal its
  pin) is the evidence that the class is honest.

## 4. Landed rows

The record of each is its CHANGELOG entry; what later rows rely on is in §2
and §3.

| Row | Version | What it left |
|-----|---------|--------------|
| UC1 — Measure each carve | `v0.37.2` | every carve reading prints its cells' sizes; byte pins beside cell pins; the kinds a retype accepts are derived from its decode, each held to a pinned carve and delete |
| UC2 — Bookkeeping tables become ghosts (D3) | `v0.37.15` | `objectIndex`, `objectIndexSet` and `objectTypes` erased, agreement in the invariant bundle (`bookkeepingAgrees`); 5 cells fewer per carve |
| UC3 — Pre-size the store at boot (D4) | `v0.37.16` | the boot's store at `bootTableCapacity`; `tablesPresized` in the bundle; a kernel write never grows the store |
| UC4 — A carve owns its cells | `v0.37.17` | copies build their own target cells; the reuse sites found in the generated C written out of line, each proven equal; no scanner kept (owner decision) |
| UC5 — The region allocator, inert | `v0.37.18` | `rust/sele4n-hal/src/region/`: the per-granule map reserved from RAM, range headers with live counts, a lock-free free, routing by address, the per-core context, the live-range backstop |

## 5. Rows to come

Each row lists the cells it decides and where they go, and names the boundary
cell of each rule it adds. Acceptance is stated as exerciser readings
(`heap-allocations-per-syscall`) and census rows (§6); unless a row says
otherwise, every other reading stays as it was. Each row starts by
re-measuring its cells and its fan-out on the tree it starts from.

**Running beside other work.** UC6 and UC7 touch neither the thread record nor
the wait-queue links, so they may start while the wait-queue work (WS-WQ) is
still landing; they touch different files from each other and may run in
parallel. UC8 onward rebuild the per-kind builders (`carvedTcb`, the endpoint
and notification records), so they start after WS-WQ's shared queue links have
landed. Every row shrinks `SeLe4n/Testing/NoAllocationPins.lean` and moves
`carve_cells`; take main once before opening, as with any pin.

### UC6 — Kernel writes reach no growing store write

**Landed at `v0.37.207`.** The store's growth path and its heap terms are
deleted; a carve proves its child id below the store's capacity. One census
row is left, `storeObjectPresentImpl._redArg` (2 fresh sites, the donation
path's returned state), which the donation path's checks-first PR clears.

- **Work.** Every compiled path from a kernel entry writes the store through
  `insertNoResize` with its room proven (F7; the bundle's `tablesPresized` and
  `objectIndexBounded`). On `3b142a8` none did: the census reach had
  `ObjectStore.insert` called from `storeObjectImpl` (11 callers, 10 of them
  IPC and scheduler code), `withObjectInserted` (the retype),
  `setMCPriorityOnCore`, `schedContextUnbind` and `setThreadCpuAffinity`.
  `ObjectStore.insert` stays the specification and the test harness's write;
  nothing compiled from a kernel entry reaches it.
- **Design** (chosen 2026-12-26). The retype proves its new id has a slot; a
  write to a present id is an in-place write that never grows; the store's
  object count becomes a ghost, so the room check reads only the id. The ten
  IPC and scheduler callers of `storeObjectImpl` move after WS-WQ's go-ahead
  on those files.
- **Not in this row.** The cold arms for an id at or past `2^32` (`slotIndex`,
  `insertNoResizeCold`, `eraseCold`, reached through `get?` from about 60
  readers) stay: F7's bound is an invariant, not a type, and cannot remove a
  compiled arm. UC7 removes them by narrowing object ids to 32-bit words.
- **Measure first.** The compiled callers of `ObjectStore.insert` and
  `ObjectStore.erase` (the census's reach walk names them), each one's room
  proof, and whether `bootTableCapacity` can fall to `maxObjects + 1` (D4).
- **Census.** Leaves: `ObjectStore.grow` (4), `grownCapacity` (2), `insert`
  (1), `erase`'s count arithmetic (1), `insertNoResizeImpl`'s count add (1):
  9 sites. Its fresh site (the new slot's
  `some`) moves with UC9.
- **Boundary.** The write at the last id of the last label's range succeeds in
  place; the harness's write past the capacity still grows (the specification).
- **Acceptance.** 13 census sites leave the pin; every QEMU reading is
  unchanged.

### UC7 — Honest sizes, owned once (D5)

- **Work.**
  - Set `objectTypeAllocSize`, `CarveRequest.sizeW` (`RetypePerform.lean:226`)
    and `cnodeSlotBits` (`ScrubAndUntyped.lean:941`) to each kind's footprint
    plus UC5's range header (`24 + S/32` bytes for a range of `S`,
    `region::header_bytes`), rounded up to a power of two and to at least
    512 B (D7). §6 gives the sizes; a CNode slot grows from 32 B to 256 B
    (`cnodeSlotBits` 5 → 8), so a CNode's size still scales with its radix. A
    scheduling context's size stays the caller's, at least its footprint.
  - The size and window arithmetic become words as they are rewritten:
    `CarveRequest.size`, `retypeWindowAddressRefusal`,
    `retypeWindowSlotsRefusal`, `retypeWindowRefusal`,
    `untypedRetypeWindowCode`, `untypedRetypeWindowRefusal`,
    `untypedRetypePerformCode`.
  - Object ids become 32-bit words, so the store holds no id of `2^32` or
    more and its wide-id arms go: `slotIndex` (1), `insertNoResizeCold` (2),
    `eraseCold` (1), moved here from UC6. The owner accepted a limit of about
    4 billion objects with the link packing of 2026-12-25, and the packed
    thread links already carry 32-bit codes.
  - Re-run the proofs (`alignedCarveIndex` and the alignment lemmas keep their
    form; about 76 references in 6 files at `v0.37.202`).
  - `rust/sele4n-abi` (`CNODE_SLOT_BITS`, `MIN_SCHED_CONTEXT_SIZE_BITS` and a
    new per-kind size table, `src/args/lifecycle.rs`) is checked against the
    Lean definition by a boundary probe that runs the compiled Lean
    (`SeLe4nBoundaryProbes`), not by a second hand-written list. The spec
    cites the definition.
  - The exerciser checks a relation: each carve's measured bytes are at most
    the size the carve was charged.
- **The check is seL4's.** `canAllocate` (`SeLe4n/Model/Object/Types.lean:1861`)
  against the free index is `decodeUntypedInvocation`'s `seL4_NotEnoughMemory`
  check; with honest sizes it is the bound.
- **Boundary.** An untyped whose free bytes past the aligned index equal the
  size succeeds; one alignment unit fewer is refused with
  `untypedRegionExhausted` (a new case in `tests/NegativeStateSuite.lean`).
- **Acceptance.** About 39 census sites (the words above, and UC6's four
  wide-id arms) leave the pin; the
  carve pins are unchanged; the new negative case refuses.
- **Landed** (`v0.37.216`). Every kind is charged its honest size (§6's
  "Charged (UC7)" column, a TCB 2048 B), and `sele4n-abi`'s `object_size` is
  held to the compiled decode and `CarveRequest.size` by the boundary probe
  (`sele4n_probe_carve_size`, `tests/carve_size.rs`). The exerciser prints
  each carve's charge and the heap gate holds every kind's built bytes under
  it, except the ASID pool, whose 8,248 heap bytes exceed its 8 KiB charge
  until UC10 (a `docs/REGISTERED_DEBT.md` row). The retype window's loops,
  its range checks, the carve's size and the id pool's counters and walk are
  words: the window's refusal and carve loops count in `UInt64`
  (`untypedRetypeWindowRefusalCodeW`, `untypedRetypeWindowResultCodeW`), the
  range check reads the CNode's size as `1 <<< radix`
  (`retypeWindowRefusal`), a carve's size is read as a word and whether it
  fits one (`CarveRequest.sizeWordW`, `sizeFitsW`), and the id pools carry a
  count bound below `2 ^ 32` in their type (`IdPools`), so their walk counts
  in a 32-bit word (`poolIndexWord`). The new negative cases refuse (room
  measured from the aligned index; a pool the heap cannot hold). The
  allocation census goes from 400 sites to 362 against `v0.37.215` (rows 132 to
  120), with no new row in any pin and the state-hold gate unchanged at 96. **Moved to UC8:** object ids as 32-bit words and the store's
  four wide-id arms. They were taken out of this row's PR (2026-12-27) and
  now open UC8's work.

### UC8 — Clearing as seL4 does it: at the reset, preemptibly

Taken from WS-VZ's VZ5.20, which the hypervisor plan marks done here. Three
sub-tasks; UC8.2 takes two PRs, the others one each. UC8.2 and UC8.3 touch different code and may land in
either order; each consumes only UC8.1.

#### UC8.1 — The reset, the boot pass and the cleared fact

- **Work.**
  - A retype through an untyped capability with no derivation child and a
    nonzero free index first resets it, as seL4's `resetUntypedCap` does: it
    clears the region downward from the free index a chunk at a time
    (one physical page per chunk, never crossing one whatever the region's
    alignment, one `PhysicalWrite.zeroRange` ledger entry per chunk),
    stores the progress in the capability's free index, and stops at
    `deletePreemptAfter` chunks with `.preempted`; the re-issued call resumes
    from the saved index (`untypedRetypeReset`, `UntypedRegionReset.lean`;
    compiled exit `retypeResetPreempted`). A chunk writes only
    `[chunk start, free index)`, so a free index past the region is first
    lowered to its size.
  - The boot marks every untyped capability fully used
    (`markBootUntypedsFull`, `Boot/UntypedsFull.lean`), as seL4's
    `create_untypeds` does, so each untyped's first retype clears it. The pass
    runs before the capability linking, which reads and writes no free index.
  - The boot refuses a configuration whose thread slots hold the wrong kind
    (`bootThreadSlotsHoldTheirKinds`: the CSpace root a CNode, the VSpace root
    a root table, the IPC buffer a frame, the fault handler an endpoint), and
    an untyped whose region ends past `2^64` (`untypedEndsInAddressSpace`).
    The normal configuration paths already check the same kinds
    (`cspaceRootSourceAdmitted`, `vspaceRootSourceAdmitted`,
    `faultHandlerSourceAdmitted`, `ipcBufferSourceAdmitted`).
  - The carve still zeroes each frame, page table and VSpace root it makes
    (`CarveRequest.scrub`) until UC8.2 proves it may stop.
- **Proofs.** `untypedRegionsCleared` (every RAM untyped region reads zero from
  each capability's free index up) holds at boot
  (`bootFromPlatformCheckedStartedFor_untypedRegionsCleared`) and is kept by a
  reset run to the end or preempted partway and by every carve
  (`untypedRetypeInvoke_preserves_untypedRegionsCleared`); `untypedRegionsFit`
  holds at boot. The stale-data theorem `untypedRetypeInvoke_newFramesZeroed`:
  every frame a retype makes reads zero.
- **Not proved here** (UC8.2): that a user or kernel store lands only below
  the free index of every untyped capability covering it, and the cleared and
  fit facts across every entry other than the retype.
- **Tests.** `VSpaceCapabilityBindingSuite` §5e: another domain's word at the
  top of a full untyped; the first retype is preempted with the top page
  already cleared, the re-issued call carves at the base and every page was
  cleared by the reset's ledger entries. The QEMU exercisers re-issue a
  restarted retype and read 0 heap allocations across all its calls.

#### UC8.2 — Stores stay below the free index; the carve stops zeroing

- **Work.**
  - An invariant over capabilities and live mappings: every mapped frame, page
    table and kernel object lies below the free index of each untyped
    capability whose region covers it.
  - The user store becomes an explicit model step: a write into a frame mapped
    writable in the current VSpace. Its theorem says the write keeps
    `untypedRegionsCleared`. The kernel's own stores, and a thread holding a
    stale TLB entry for an unmapped frame, are covered too (citing the
    shootdown theorems where they already give it).
  - Each per-arm proof is stated so WS-PK can carry the same facts across
    every entry.
  - Then a carve no longer zeroes a frame, page table or VSpace root; a frame's
    creation records only its cache clean (`PhysicalWrite.unifyPage`), as
    seL4's `createObject` does, so a guest that starts with its MMU off reads
    the zeroes (Odo X16). MakePool, which carves its pool frame from index 0
    without a reset, zeroes that frame itself.
  - First step: measure how many arms the invariant touches.
- **Proofs.** `untypedRetypeInvoke_newFramesZeroed` keeps its statement, now
  from the cleared fact alone.
- **Acceptance.** A frame carve after a reset writes no zero; every heap
  reading unchanged.
- **First part, landed at `v0.37.222`.** The cleared fact is stated over a
  proof-only hardware memory (`hwView`: the ledger applied in hardware order),
  since the model's memory never sees an IPC buffer store. Proved: the retype
  keeps it and its new frames read zero there without the zeroing; the user
  store step, a stale TLB entry included, keeps it; boot gives every starting
  fact; `hwCleared_run` carries it across a run **given** (A) every other
  entry keeps it across its recorded writes and (B) every entry keeps the TLB
  invariant, quiescence, `mappedWritablePagesBelowFreeIndex` and the retype's
  premises at its exit; a witness run meets both non-vacuously. Recorded: the
  non-interference projection does not see IPC buffer stores (WS-PK). Also in
  that PR: the boot refuses an untyped over a page the kernel's boot root maps
  (`untypedClearOfBootRoot`), the IPC buffer lookup answers only at its
  1024-byte alignment, and the window draws its ids in place.
- **Second part, landed at `v0.37.227`.** The page invariant
  `pagesBelowFreeIndex` (no page an object owns, a mapped page included, lies
  above the free index of a RAM untyped capability covering it) is a
  conjunct of every arm's stage (`MappingStage H`), and each kernel entry's
  claim (`…_pagesBelowFreeIndex`, seven entries) gives it on the committed
  state together with (A): the entry's writes keep the hardware's cleared
  bytes (`ClearedStage`). It yields (B)'s mapping fact
  (`mappedWritablePagesBelowFreeIndex`). The syscall entry, which can retype,
  takes the retype's page premises (`retypePagePremises`: the capability
  bundle, the regions fit, the **carve placement**, an owned page's bytes in a
  RAM untyped's region lie in one of its carve records and the records lie
  below every covering free index, and **R2**, the bytes a retype hands out are
  required zero through its source alone), named premises WS-PK carries beside
  B1, B2 and B4; boot proves them and the page invariant, and the witness run
  satisfies the placement and R2 non-vacuously, a carved frame's page lying
  in its record below the free index.  **R1**, the bytes a retype
  hands out hold no owned page, was a premise until `v0.37.229` and is now a
  theorem of the bundle, the bookkeeping and the placement
  (`retypeHandOutOwnsNoPage_of_carvePlacement`).
- **Moved to WS-PK** (coordinator, 2026-12-27): removing the carve's zeroing,
  and the `unifyPage`-only frame creation and MakePool's own zeroing with it.
  It waits for the TLB invariant, shootdown quiescence and the retype's
  premises to be carried across every entry (`docs/REGISTERED_DEBT.md`). The
  **Work** and **Acceptance** items above about the zeroing belong there now.

#### UC8.3 — Object ids as 32-bit words

- Moved from UC7: object ids become 32-bit words, so the store holds no id of
  `2^32` or more and its wide-id arms go (`slotIndex` 1,
  `insertNoResizeCold` 2, `eraseCold` 1). Runs in the window the owner's
  queue opens for it.
- **Landed `v0.38.28`.** `slotIndex`'s site left (an id's number is a 32-bit
  word); `eraseCold`'s and one `insertNoResizeCold` site had gone before.
  **Left:** `insertNoResizeCold`'s fresh site and the cold arms. Lean cannot
  rule out an array longer than the platform's index word, so each compiled
  store operation keeps a `Nat`-indexed arm for an array whose size wraps
  `USize`. It clears with a capacity bound on `ObjectStore`, carried as a
  field, that keeps the array shorter than the index word's range (no slot
  past `2^32` holds an object, `HighNone`, so growth past it buys nothing).
  Every operation then indexes by `id.word.toUSize` alone; owner UC11,
  which already rewrites the store's growth.

### UC9 — Carve the kernel kinds into their range (D8)

- **Work.**
  - An `@[extern "sele4n_build_carved_object", never_extract] def` takes the
    range (`ut.regionBase + carveIndex`, the size) and the carve's scalars, not
    a built object (F1). Its Lean body is the model's builder, so no proof
    changes. The Rust side enters this core's context, calls the `@[export]`ed
    builder (today's `CarveRequest.objectW` arms), builds the store slot's
    `some` cell in the same window, and leaves the context.
  - The census gains the `regionCell` class (D8), tested by breaking the
    relation: a builder also reached from an entry without the extern fails.
  - The allocation pin's `WordArray.pushZeros` row (the zero fill of a fresh
    array) leaves here, once the physical-write ledger's fixed-size buffer
    (the pins work) has removed its other caller, the ledger's growth.
  - A carved CNode's slot, link and occupancy arrays are taken from the
    cleared range without a fill (UC8), which closes the debt row "The zero
    fill of a carved CNode": `LoopBounds` then holds no `owed` row.
  - Record in `docs/CLAIM_EVIDENCE_INDEX.md` that containment is a Rust fact
    (§1).
- **Kinds.** TCB, endpoint, notification, CNode, reply and scheduling context.
- **Census.** Leaves (to `regionCell`): `carvedTcb` (2), `carvedCNodeImpl` (6),
  `Reply.empty` (1), `SchedContext.empty` (1), `WordVec.zero` (2),
  `WordArray.pushZeros` (1), `storeObjectImpl` (6), `insertNoResizeImpl`'s
  fresh site (1), and these kinds' share of `CarveRequest.objectW`.
- **Boundary.** The first cell is the range header's successor; the last ends
  at or before the range's end, which UC7's size makes so.
- **Acceptance.** Every carve of these kinds reads 0 from the kernel heap; the
  new `region-cells` reading equals each kind's byte pin.

### UC10 — Page kinds and device untypeds (D1)

- **Split** (measured at `v0.38.16`), in three PRs:
  - UC10.1 (`v0.38.20`, landed): tables, roots and pools built in their range.
    The walked page is the range's top page, declared in the HAL range
    header, and `admit_page_zero` admits only zeros of exactly that page.
  - UC10.2: the descriptor array is the walked page itself, so descriptor
    stores leave the ledger, with the unshared proof and the HAL address
    check.
  - UC10.3: the metadata page and the device boot pool.

- **Work** (D1).
  - A page table and a VSpace root are carved as one range holding the
    header, the record and the side array, then the descriptor array the MMU
    walks, page aligned; the allocator's bump stops before it. The table's
    descriptor stores leave the physical-write ledger. An ASID pool is carved
    into its own range.
  - A frame's and a child untyped's record is built in the record table's
    place for the child's id (`buildObjectRecord`,
    `rust/sele4n-hal/src/record_table.rs`), from RAM and device untypeds
    alike. Boot reserves the table (`maxObjects` × `recordPlaceBytes`, plus a
    state word per place) and hands the HAL both sizes, which it refuses if
    they differ from its own. The record takes no byte of the untyped, so
    `canAllocate` is unchanged.
- **Census.** Leaves: `untypedNextPageTableW` (1), `untypedNextVSpaceRootW` (1),
  `TableEntries.zeroBytes` (1) and `CarveRequest.objectW`'s seven page-kind and
  untyped sites (`KernelObject.frame`, `.pageTable`, `.vspaceRoot`,
  `.asidPool`, `.untyped`, `FrameObject.mk`, `AsidPool.mk`; measured at
  `v0.38.13`, UC9 takes the other eight).
- **Boundary.** The carve that fills an untyped exactly succeeds (a 4 KiB
  untyped into one frame, a 16 KiB untyped into four frames, a `2^n` untyped
  into two halves) and the next is refused with `untypedRegionExhausted`, from
  RAM and from a device untyped, and again after the untyped's reset. A place
  is begun only for an id no object holds (`windowObjId_recordPlace_fresh`:
  a window's ids and every pool's free ids name no object); the HAL's live
  bit halts a second begin of a live place, tested by a planted double use.
- **Acceptance.**
  - Frame, page-table, VSpace-root, ASID-pool and child-untyped carves, from
    RAM and device untypeds, read 0 from the kernel heap; their region
    readings equal their pins.
  - **Every object fits where it is built, checked at build time**
    (`SeLe4n/Testing/CarveFit.lean`): it runs the compiled IR of the record
    builder and of the range builder for every kind built in its own range
    (thread, endpoint, notification, reply, scheduling context, CNode at
    every radix, page table, VSpace root, ASID pool), counts every cell the
    runtime would allocate, and fails when a record passes its place or the
    range header plus the cells pass the kind's range. Tested by planted
    objects one word too large, a thread among them.
  - The record and device fill scenarios (exerciser image only; the device
    untyped covers a window the board's memory map leaves empty) each run
    twice, around a reset. A device carve touches no memory, neither zeroing
    nor cache maintenance, so reaching the end of the device fill over an
    unpopulated window is the evidence.
  - **The descriptor array is never shared**: a proof that every write to a
    table's descriptor array reaches it unshared, so the compiler's
    copy-if-shared branch never runs on it, and the census reports no
    copy-if-shared site on it. Tested by planting a second reference and
    confirming the check fails.
  - **The address check**: at every table write the HAL checks that the
    descriptor array's data address is the table's page, the one the parent
    descriptor (or TTBR) names, and halts otherwise. Tested by a planted copy.
  - A map writes its descriptor once: the physical-write ledger records no
    descriptor store for a table.

### UC11 — Retire the heap capacity (D6)

- **Landed at `v0.38.32`.** The free-bytes field, its entry read, the FFI
  extern and the HAL export are gone; every heap size, the window's heap words
  and the heap theorems with them. The admission keeps the other half of
  `heapAdmitted`, the object store's slot for the child (`ObjectStore.fits`),
  as the first conjunct of `untypedRetypeAdmittedAt` and the carve refusal's
  `slotOk`; its theorems are `untypedRetypeObject_storeFull` and
  `untypedRetypeObject_ok_childSlot`. CC-9 left the inventory (eight
  channels), both heap debt rows closed, and the exerciser's heap refusal
  retired; `untyped-retype-region-exhausted` measures the bound.
- **Work.** Delete the heap check, its theorems, its readings and the covert
  channel entry in one cut. The set is **derived**: every declaration whose
  code view names `heapAdmitted`, `heapBytes`, `HeapBytes`,
  `kernelHeapFreeBytes` or `heapFree`, plus every by-name consumer (Tier 1
  censuses, Tier 3 anchors, the exerciser's expected set). At `v0.37.202` that
  is 14 files: the carve's and the window's admission
  (`ScrubAndUntyped.lean`, `RetypePerform.lean`, `RetypeWindow.lean`,
  `RetypeWindowAdmission.lean`), `MachineState.kernelHeapFreeBytes`
  (`SeLe4n/Machine.lean:1272`) and `withKernelHeapFreeBytes`
  (`SeLe4n/Kernel/Architecture/IpcBufferRead.lean:738`), the entry's read
  (`SyscallDispatchEntry.lean:1003,1104`), `ffiKernelHeapFreeBytes`
  (`SeLe4n/Platform/FFI.lean:4976`) and `ffi_kernel_heap_free_bytes`
  (`rust/sele4n-hal/src/ffi.rs:2018`), `acceptedCovertChannel_heapAdmission`
  and its evidence, `KernelGuaranteeCensus` rows, `heap_refused_retype`
  (`rust/sele4n-hal/src/smp_exercisers.rs:21750`), the negative cases
  (`tests/NegativeStateSuite.lean:1681-1712`) and the Tier 3 anchors.
- `heapAdmitted` is **retired, not replaced**: UC7's `canAllocate` is the
  bound.
- **Census.** Leaves: `CarveRequest.objectHeapBytes` (3),
  `CarveRequest.windowHeapBytes` (3), `storeInsertGrowHeapBytes` (2),
  `storeWindowGrowHeapBytes` (3).
- **Boundary.** The `untyped-retype-heap-refused` scenario retires; the
  `untyped-retype-region-exhausted` scenario measures the bound.
- **Acceptance.** Every pin holds; the census has no row of this workstream's;
  both heap debt rows close (D6), and CC-9 leaves
  `acceptedCovertChannelsPerCore`.

### UC12 — Lifetime evidence per kind (D2), and closure

- **Work.** One QEMU scenario per kind: carve; delete and revoke (every cell
  freed, the range's live count 0); reset the untyped (its clear passes the
  backstop); carve a frame over the same bytes. A leaked-cell hook (an
  exerciser-only build) keeps one cell alive past its delete.
- **Boundary.** With the hook, the leaked cell's range reads live count 1 and
  the reset's clear halts (UC5's backstop).
- **Acceptance.** Each kind reads live count 0 after its delete, and its reset
  passes; the hook run halts at the reset's clear with the range named.
- **Closure duty.** The full documentation sweep against WS-UC's final tree
  (spec, GitBook chapters on untyped memory, retype and the heap, README
  metrics, `docs/DEVELOPMENT.md`, `docs/CLAIM_EVIDENCE_INDEX.md`, the debt
  index row, `docs/agent_guide/WORKSTREAM_CONTEXT.md`), and the refresh of
  every not-yet-started plan, in this row or the very next PR.

### UC13 — Frame and untyped records as words (D1)

- **Order.** After the 32-bit id sweep (UC8.3) and the file layout move,
  and before `maxObjects` is ever raised: the table's cost grows with
  `maxObjects`, and the sweep and the move each rewrite the readers this row
  rewrites.
- **Work.** A frame's and a child untyped's record become two or three words
  in a word array of the store, indexed by id, in place of a 64 B place in the
  record table; every reader and writer of the two kinds moves to word
  accessors through `@[csimp]` equalities, and the record table and its boot
  reservation go.
- **Measured at UC10.3** (to be measured again at this row's start):
  about 300 compiled definitions in about 60 files would need a fast form,
  85 definitions in 38 files reading frames, 110 in 38 reading untypeds, and
  113 in 44 generic readers (`getObject?` callers that match on any kind),
  against 283, 333 and 479 theorems. **The generic readers are the catch**:
  each answers a frame or an untyped today from one `KernelObject`, so each
  needs a word case and a proof that it agrees. What carries over unchanged:
  the record extern's single entry point, the freshness theorem
  (`windowObjId_recordPlace_fresh`, which is about ids, not places), the
  exerciser's fill scenarios and the fit check.
- **Exit test before the work.** Remeasure the counts above, then prototype
  the VSpace map's reader of a frame on words, with its proofs, and price the
  row from that prototype. If it costs more than the table's memory is worth
  at the `maxObjects` then planned, the row closes with the table kept.
- **Acceptance.** No record table, no boot reservation for it, and every
  UC10 fill scenario still passes; if UC12 closes first, this row becomes the
  debt index's entry with this text.

## 6. Sizes and census rows at `v0.37.202`

**Per kind.** Cells and bytes are `carve_cells` (F3), measured in the kernel
heap, where an array past the largest small class is a run of whole pages. The
charged size is D5's: the smallest power of two, at least 512 B, that holds the
footprint and its range header. The tables' sizes are D1's. seL4's
sizes are its AArch64 MCS object sizes, to be re-read from its source at UC7.

| Kind | Cells / bytes | Charged today | Charged (UC7) | seL4 |
|------|--------------:|--------------:|--------------:|-----:|
| endpoint | 3 / 56 | 16 | 512 | 16 |
| notification | 3 / 152 | 64 | 512 | 64 |
| reply | 3 / 88 | 32 | 512 | 32 |
| TCB | 8 / 1872 | 2048 | 2048 | 2048 |
| scheduling context (size 7) | 3 / 312 | 128 | 512 | 128 minimum |
| CNode, radix 2 | 6 / 728 | 128 | 1024 (256 B a slot) | 128 (32 B a slot) |
| frame | 3 / 64 | 4096 | 4096; record in its id's table place | 4096 |
| page table | 4 / 12376 | 4096 | 16384 | 4096 |
| VSpace root | 4 / 12352 | 4096 | 16384 | 4096 |
| ASID pool | 4 / 8248 | 4096 | 8192 | 4096 |
| child untyped (size 12) | 3 / 64 | 4096 | 4096; record in its id's table place | 4096 |

The record table is `maxObjects` × 64 B plus a two-byte state word per place
(4 MiB and 128 KiB at 65536 ids), reserved at boot whatever the untypeds hold.

A CNode slot is 144 B of arrays (a capability's eight words, its link words
and its occupancy), which is what makes the slot 256 B charged; shrinking the
slot layout toward seL4's 32 B is outside this workstream.

**Census rows.** Of the 130 census sites the pins work grouped under object
creation, 98 leave the pin in this workstream's rows (UC6 9, UC7 39, UC9 20,
UC10 4, UC11 11, and `CarveRequest.objectW`'s 15 split between UC9 and UC10).
The other 32 are plain word conversions that need none of it and can be made
at any time: `WordArray.get`, `set`, `getRec`, `setRec` (24), `ObjIdPool.popN`,
`push` and `poolIndexWord` (5), `CapDerivationTree.addEdge` (1),
`retypedObjectIdExport` and `retypedObjectIdWord` (2).

## 7. The seL4 behaviours this follows

| Behaviour | seL4 | Rows |
|-----------|------|------|
| The retype's size check | `decodeUntypedInvocation` (`src/object/untyped.c`): it aligns the free index to the object size, then answers `seL4_NotEnoughMemory` when `(untypedFreeBytes >> objectSize) < nodeWindow` | UC7, UC11 |
| The reset | `resetUntypedCap` (`src/object/untyped.c`): when `ensureNoChildren` succeeds, it clears the region a chunk at a time with a preemption point between, and sets the free index to 0. Bytes freed earlier return only here | F4, UC5, UC8, UC12 |
| No user mapping covers untyped memory that holds objects | The retype carves only the free region (l4v's `pspace_no_overlap` and `valid_untyped`), and an untyped's memory is cleared at its reset, so a frame carved from it is already zero and its creation only cleans the cache (re-read against seL4's `createObject` at UC8's start). So no frame capability names bytes that hold a live object | F6, UC5 (the backstop), UC8, UC12 |
