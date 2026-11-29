using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class CoreAbacusDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/CoreAbacus";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A core has no hook of length exactly k+1. The abacus expresses this condition by closure of occupied positions upwards by the period k+1.", H("CoreAbacus"), Blocks(
            Paragraph(Text("A core has no hook of length exactly k+1. The abacus expresses this condition by closure of occupied positions upwards by the period k+1.")),
            Describe.Lean(DescribeId.Create("coreabacus-hooklength"),
                DeclarationHandle.Create(Module + ".hookLength"), H("hookLength"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def hookLength (κ : YoungDiagram) (c : ℕ × ℕ) : ℕ"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("coreabacus-iscore"),
                DeclarationHandle.Create(Module + ".IsCore"), H("IsCore"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def IsCore (k : ℕ) (κ : YoungDiagram) : Prop"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("coreabacus-abacusbead"),
                DeclarationHandle.Create(Module + ".abacusBead"), H("abacusBead"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def abacusBead (κ : YoungDiagram) (j : ℕ) : ℤ"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("coreabacus-abacushole"),
                DeclarationHandle.Create(Module + ".abacusHole"), H("abacusHole"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def abacusHole (κ : YoungDiagram) (i : ℕ) : ℤ"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("coreabacus-occupied"),
                DeclarationHandle.Create(Module + ".Occupied"), H("Occupied"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def Occupied (κ : YoungDiagram) (x : ℤ) : Prop"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("coreabacus-abacusbead-strictmono"),
                DeclarationHandle.Create(Module + ".abacusBead_strictMono"), H("abacusBead_strictMono"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem abacusBead_strictMono (κ : YoungDiagram) : StrictMono (abacusBead κ)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coreabacus-abacushole-strictanti"),
                DeclarationHandle.Create(Module + ".abacusHole_strictAnti"), H("abacusHole_strictAnti"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem abacusHole_strictAnti (κ : YoungDiagram) : StrictAnti (abacusHole κ)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coreabacus-abacusbead-lt-hole-iff"),
                DeclarationHandle.Create(Module + ".abacusBead_lt_hole_iff"), H("abacusBead_lt_hole_iff"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem abacusBead_lt_hole_iff (κ : YoungDiagram) (i j : ℕ) : abacusBead κ j < abacusHole κ i ↔ (i, j) ∈ κ"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coreabacus-abacus-hook-gap"),
                DeclarationHandle.Create(Module + ".abacus_hook_gap"), H("abacus_hook_gap"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem abacus_hook_gap (κ : YoungDiagram) {i j : ℕ} (hc : (i, j) ∈ κ) : (hookLength κ (i, j) : ℤ) = abacusHole κ i - abacusBead κ j"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coreabacus-abacushole-of-ge-height"),
                DeclarationHandle.Create(Module + ".abacusHole_of_ge_height"), H("abacusHole_of_ge_height"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem abacusHole_of_ge_height (κ : YoungDiagram) {i : ℕ} (hi : κ.colLen 0 ≤ i) : abacusHole κ i = -(i : ℤ) - 1"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coreabacus-abacus-not-occupied-iff"),
                DeclarationHandle.Create(Module + ".abacus_not_occupied_iff"), H("abacus_not_occupied_iff"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem abacus_not_occupied_iff (κ : YoungDiagram) (x : ℤ) : ¬ Occupied κ x ↔ ∃ i : ℕ, abacusHole κ i = x"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coreabacus-exists-abacus-translate"),
                DeclarationHandle.Create(Module + ".exists_abacus_translate"), H("exists_abacus_translate"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem exists_abacus_translate (occupied : ℤ → Prop) (low : ∀ x < 0, ¬ occupied x) (cutoff : ℕ) (high : ∀ x : ℤ, (cutoff : ℤ) ≤ x → occupied x) : ∃ κ : YoungDiagram, ∃ shift : ℕ, ∀ x : ℤ, Occupied κ x ↔ occupied (x + shift)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coreabacus-iscore-iff-abacus-closed"),
                DeclarationHandle.Create(Module + ".isCore_iff_abacus_closed"), H("isCore_iff_abacus_closed"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem isCore_iff_abacus_closed (κ : YoungDiagram) (k : ℕ) : IsCore k κ ↔ ∀ x : ℤ, Occupied κ x → Occupied κ (x + (k + 1 : ℤ))"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coreabacus-abacus-residue-tail"),
                DeclarationHandle.Create(Module + ".abacus_residue_tail"), H("abacus_residue_tail"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem abacus_residue_tail (κ : YoungDiagram) (k : ℕ) (core : IsCore k κ) (r : Fin (k + 1)) : ∃! b : ℤ, b % (k + 1 : ℤ) = r.val ∧ ∀ x : ℤ, x % (k + 1 : ℤ) = r.val → (Occupied κ x ↔ b ≤ x)"))), DescribeRole.Theorem)), []));
}
