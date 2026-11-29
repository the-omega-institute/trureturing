using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class CoreCornerPacketsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/CoreCornerPackets";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adding all corners of one residue changes the adjacent runner thresholds. Their ranks determine the resulting raw row update.", H("CoreCornerPackets"), Blocks(
            Paragraph(Text("Adding all corners of one residue changes the adjacent runner thresholds. Their ranks determine the resulting raw row update.")),
            Describe.Lean(DescribeId.Create("corecornerpackets-content"),
                DeclarationHandle.Create(Module + ".content"), H("content"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def content (c : ℕ × ℕ) : ℤ := (c.2 : ℤ) - c.1"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corecornerpackets-consecutive-residue-ne"),
                DeclarationHandle.Create(Module + ".consecutive_residue_ne"), H("consecutive_residue_ne"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem consecutive_residue_ne (k : ℕ) (hk : 0 < k) (x : ℤ) : (x + 1) % (k + 1 : ℤ) ≠ x % (k + 1 : ℤ)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("corecornerpackets-sameresidue-corner-boundary"),
                DeclarationHandle.Create(Module + ".sameResidue_corner_boundary"), H("sameResidue_corner_boundary"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem sameResidue_corner_boundary (κ τ : YoungDiagram) (k : ℕ) (hk : 0 < k) (r : ℤ) (same : ∀ c ∈ τ.cells \\ κ.cells, content c % (k + 1 : ℤ) = r) {i j : ℕ} (hc : (i, j) ∈ τ.cells \\ κ.cells) : abacusHole κ i = content (i, j) - 1 ∧ abacusBead κ j = content (i, j) ∧ abacusHole τ i = content (i, j) ∧ abacusBead τ j = content (i, j) - 1"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("corecornerpackets-runner-eq-iff"),
                DeclarationHandle.Create(Module + ".runner_eq_iff"), H("runner_eq_iff"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem runner_eq_iff {k : ℕ} {x y : ℤ} : runner k x = runner k y ↔ x % (k + 1 : ℤ) = y % (k + 1 : ℤ)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("corecornerpackets-tailmin-runner"),
                DeclarationHandle.Create(Module + ".tailMin_runner"), H("tailMin_runner"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem tailMin_runner (κ : YoungDiagram) (core : IsCore k κ) (r : Fin (k + 1)) : runner k (tailMin κ k core r) = r"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("corecornerpackets-sameresidue-occupancy-changes"),
                DeclarationHandle.Create(Module + ".sameResidue_occupancy_changes"), H("sameResidue_occupancy_changes"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem sameResidue_occupancy_changes (κ τ : YoungDiagram) (hk : 0 < k) (hle : κ ≤ τ) (residue : ℤ) (same : ∀ c ∈ τ.cells \\ κ.cells, content c % (k + 1 : ℤ) = residue) : (∀ x : ℤ, (∃ c ∈ τ.cells \\ κ.cells, content c = x) ↔ Occupied κ x ∧ ¬ Occupied τ x) ∧ (∀ x : ℤ, (∃ c ∈ τ.cells \\ κ.cells, content c = x + 1) ↔ ¬ Occupied κ x ∧ Occupied τ x)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("corecornerpackets-sameresidue-core-packet"),
                DeclarationHandle.Create(Module + ".sameResidue_core_packet"), H("sameResidue_core_packet"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem sameResidue_core_packet (κ τ : YoungDiagram) (hk : 0 < k) (core : IsCore k κ) (core' : IsCore k τ) (hlt : κ < τ) (residue : ℤ) (same : ∀ c ∈ τ.cells \\ κ.cells, content c % (k + 1 : ℤ) = residue) : ∃ r s : Fin (k + 1), s = runner k ((r.val : ℤ) - 1) ∧ (r.val : ℤ) = residue ∧ tailMin κ k core r < tailMin κ k core s ∧ (∀ t, tailMin τ k core' t = if t = r then tailMin κ k core s + 1 else if t = s then tailMin κ k core r - 1 else tailMin κ k core t) ∧ ∀ x : ℤ, (∃ c ∈ τ.cells \\ κ.cells, content c = x) ↔ runner k x = r ∧ tailMin κ k core r ≤ x ∧ x - 1 < tailMin κ k core s"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("corecornerpackets-rankedrunner-of-packet"),
                DeclarationHandle.Create(Module + ".rankedRunner_of_packet"), H("rankedRunner_of_packet"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem rankedRunner_of_packet (κ τ : YoungDiagram) (core : IsCore k κ) (core' : IsCore k τ) {r s : Fin (k + 1)} (hlt : tailMin κ k core r < tailMin κ k core s) (minima : ∀ t, tailMin τ k core' t = if t = r then tailMin κ k core s + 1 else if t = s then tailMin κ k core r - 1 else tailMin κ k core t) : rankedRunner τ k core' = (rankedRunner κ k core).trans (Equiv.swap r s)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("corecornerpackets-sameresidue-boundedrow-update"),
                DeclarationHandle.Create(Module + ".sameResidue_boundedRow_update"), H("sameResidue_boundedRow_update"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem sameResidue_boundedRow_update (κ τ : YoungDiagram) (hk : 0 < k) (core : IsCore k κ) (core' : IsCore k τ) (hlt : κ < τ) (residue : ℤ) (same : ∀ c ∈ τ.cells \\ κ.cells, content c % (k + 1 : ℤ) = residue) {r s : Fin (k + 1)} (hrs : tailMin κ k core r < tailMin κ k core s) (minima : ∀ t, tailMin τ k core' t = if t = r then tailMin κ k core s + 1 else if t = s then tailMin κ k core r - 1 else tailMin κ k core t) (packet : ∀ x : ℤ, (∃ c ∈ τ.cells \\ κ.cells, content c = x) ↔ runner k x = r ∧ tailMin κ k core r ≤ x ∧ x - 1 < tailMin κ k core s) : let a := (rankedRunner κ k core).symm r ∃ row : ℕ, shortHookCount κ k row = a.val ∧ ∀ j : ℕ, shortHookCount τ k j = shortHookCount κ k j + if j = row then 1 else 0"))), DescribeRole.Theorem)), []));
}
