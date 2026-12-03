using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GeneralizedCayley;

internal sealed class DoubleCosetRowsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GeneralizedCayley/DoubleCosetRows.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Right cosets and intersection sizes in double cosets.",
        H("Double Coset Rows"),
        Blocks(
            Paragraph(Text("The quotient by the right-coset relation indexes the rows of a double coset. Intersections with the companion left cosets have a uniform cardinality.")),
            Describe.Lean(
                DescribeId.Create("coset-index-type"),
                DeclarationHandle.Create(Prefix + "CosetIndex"),
                H("CosetIndex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The quotient of the group by the right-coset relation of H."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cosetindex"),
                DeclarationHandle.Create(Prefix + "cosetIndex"),
                H("cosetIndex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The quotient class of the given group element."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("rows"),
                DeclarationHandle.Create(Prefix + "Rows"),
                H("Rows"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The image of the specified subset in the right-coset quotient."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("rowindex"),
                DeclarationHandle.Create(Prefix + "rowIndex"),
                H("rowIndex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The right-coset class of a member of the specified subset, as an element of the image."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("rowindex-surj"),
                DeclarationHandle.Create(Prefix + "rowIndex_surj"),
                H("rowIndex_surj"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] (H : Subgroup G) (D : Set G), Function.Surjective (rowIndex H D)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cosetindex-eq-iff"),
                DeclarationHandle.Create(Prefix + "cosetIndex_eq_iff"),
                H("cosetIndex_eq_iff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {H : Subgroup G} (x y : G), cosetIndex H y = cosetIndex H x ↔ y ∈ rightCoset H x"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("coset-in-double"),
                DeclarationHandle.Create(Prefix + "coset_in_double"),
                H("coset_in_double"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {H : Subgroup G} {x y : G}, y ∈ D H x → rightCoset H y ⊆ D H x"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("double-outside"),
                DeclarationHandle.Create(Prefix + "double_outside"),
                H("double_outside"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {H : Subgroup G} {x : G}, x ∉ H → D H x ⊆ (↑H)ᶜ"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("iota-in-double"),
                DeclarationHandle.Create(Prefix + "iota_in_double"),
                H("iota_in_double"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x y : G}, y ∈ D H x → iota α y ∈ D H (iota α x)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("no-forbidden-in-paired"),
                DeclarationHandle.Create(Prefix + "no_forbidden_in_paired"),
                H("no_forbidden_in_paired"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, D H (iota α x) ≠ D H x → Disjoint (D H x) (omega α)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("offdiag-cell-card"),
                DeclarationHandle.Create(Prefix + "offdiag_cell_card"),
                H("offdiag_cell_card"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ (x r s : G), r ∈ D H x → s ∈ D H (iota α x) → cosetIndex H r ≠ cosetIndex H s → ((rightCoset H r ∩ iota α '' rightCoset H s) \\ omega α).ncard = (rightCoset H x ∩ leftCoset H x).ncard"))),
                DescribeRole.Theorem))));
}
