module

public meta import Rubik.Slotnet61LookaheadPacket
meta import Lean

/-! Decode compressed witnesses during elaboration. The packet checker receives
the ordinary natural-number literals and verifies their contents in the kernel. -/

public meta section

open Lean Elab Term Meta

syntax (name := archivedChoicePacket) "archived_choice_packet% " str num num : term

@[term_elab archivedChoicePacket] unsafe def elabArchivedChoicePacket : TermElab :=
    fun stx _ => withoutExporting do
  let `(archived_choice_packet% $path:str $lanes:num $stages:num) := stx | throwUnsupportedSyntax
  let stride := (lanes.getNat + 7) / 8
  let size := stride * stages.getNat
  let python := (← IO.getEnv "RUBIK_PACKET_PYTHON").getD "python"
  let child ← IO.Process.spawn {
    cmd := python
    args := #["scripts/slotnet61/packet_archive.py", path.getString, toString size]
    stdout := .piped
  }
  let data ← child.stdout.readBinToEnd
  let status ← child.wait
  unless status == 0 && data.size == size do
    throwError "Could not decode the choice packet {path.getString}"
  mkListLit (mkConst ``Nat) ((List.range stages.getNat).map fun stage =>
    mkNatLit (packetNat data (stage * stride) 32 stride))

end
