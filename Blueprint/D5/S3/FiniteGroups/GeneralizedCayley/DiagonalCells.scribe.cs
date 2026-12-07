using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GeneralizedCayley;

internal sealed class DiagonalCellsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/khaefiseiedali2026generalizedcayley");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equivariant diagonal cells and selection inside a subgroup.",
        H("Diagonal Cells"),
        Blocks(
            Paragraph(Text("Twisted translations preserve admissibility and transport the involution on diagonal cells. On H itself, invariant subsets have every admissible even size and have odd sizes exactly when there is an admissible fixed point.")),
            Describe.Lean(
                DescribeId.Create("diagonalcell"),
                DeclarationHandle.Create(Prefix + "diagonalCell"),
                H("diagonalCell"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Intersect the right coset of x with its image under the involution and remove the forbidden points."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("diagonal-stable"),
                DeclarationHandle.Create(Prefix + "diagonal_stable"),
                H("diagonal_stable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G} (x : G), Stable (iota α) (diagonalCell α H x)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("twist-diagonal"),
                DeclarationHandle.Create(Prefix + "twist_diagonal"),
                H("twist_diagonal"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G} (h x : G), h ∈ H → twist α h '' diagonalCell α H x = diagonalCell α H (x * α h)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("diagonal-equiv"),
                DeclarationHandle.Create(Prefix + "diagonal_equiv"),
                H("diagonal_equiv"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {α : G ≃* G} (ha : Function.Involutive ⇑α) {H : Subgroup G} (hH : AlphaInvariant α H) (x y : G) (hy : y ∈ D H x), ∃ e, ∀ (z : ↑(diagonalCell α H x)), ↑(e z) = twist α (Classical.choose ⋯) ↑z ∧ ↑(e ⟨iota α ↑z, ⋯⟩) = iota α ↑(e z)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("select-internal"),
                DeclarationHandle.Create(Prefix + "select_internal"),
                H("select_internal"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The internal criterion is the finite-group argument of Lemma 4.2 of Khaefi–Seiedali. ∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ [Fintype G] (a : ℕ), (∃ S ⊆ ↑H \\ omega α, Stable (iota α) S ∧ S.ncard = a) ↔ a ≤ (↑H \\ omega α).ncard ∧ (a % 2 = 0 ∨ Nonempty ↑((↑H).inter (Omega α)))"))),
                DescribeRole.Theorem))));
}
