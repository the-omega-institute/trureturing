using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GeneralizedCayley;

internal sealed class StableDoubleCosetDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform selections in involution-stable double cosets.",
        H("Stable Double Coset"),
        Blocks(
            Paragraph(Text("On an involution-stable double coset, the admissible diagonal cells have equivalent involutions. The odd-size condition is an even number of rows or an admissible fixed point.")),
            Describe.Lean(
                DescribeId.Create("rowselection"),
                DeclarationHandle.Create(Prefix + "RowSelection"),
                H("RowSelection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose an invariant subset of A with exactly b entries in each right coset meeting D."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("restrictinvol"),
                DeclarationHandle.Create(Prefix + "restrictInvol"),
                H("restrictInvol"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Apply the ambient map on the subtype of a stable set."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("restrictinvol-involutive"),
                DeclarationHandle.Create(Prefix + "restrictInvol_involutive"),
                H("restrictInvol_involutive"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} {j : G → G}, Function.Involutive j → ∀ {A : Set G} (hs : Stable j A), Function.Involutive (restrictInvol j hs)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stable-double-admissible"),
                DeclarationHandle.Create(Prefix + "stable_double_admissible"),
                H("stable_double_admissible"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, D H (iota α x) = D H x → Stable (iota α) (D H x \\ omega α)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rowindex-mem-coset"),
                DeclarationHandle.Create(Prefix + "rowIndex_mem_coset"),
                H("rowIndex_mem_coset"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {H : Subgroup G} {D A : Set G} (hAD : A ⊆ D) (a : ↑A) (x : ↑D), rowIndex H D ⟨↑a, ⋯⟩ = rowIndex H D x ↔ ↑a ∈ rightCoset H ↑x"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stable-cell-equiv"),
                DeclarationHandle.Create(Prefix + "stable_cell_equiv"),
                H("stable_cell_equiv"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let j be an involution on G preserving a subset A of D, and let x and y lie in D. The cell is indexed by the row of a point and the row of its image. It is equivalent to the intersection of A with Hx and the image of Hy under j. The stable double-coset application takes j to be iota and A to be the admissible points."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("select-stable-coset"),
                DeclarationHandle.Create(Prefix + "select_stable_coset"),
                H("select_stable_coset"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, D H (iota α x) = D H x → ∀ (b : ℕ), b ≤ (rightCoset H x \\ omega α).ncard → (b % 2 = 0 ∨ Nat.card ↑(Rows H (D H x)) % 2 = 0 ∨ ∃ y ∈ D H x, y ∈ Omega α) → RowSelection H (iota α) (D H x) (D H x \\ omega α) b"))),
                DescribeRole.Theorem))));
}
