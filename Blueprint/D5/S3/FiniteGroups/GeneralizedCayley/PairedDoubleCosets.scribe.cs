using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GeneralizedCayley;

internal sealed class PairedDoubleCosetsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GeneralizedCayley/PairedDoubleCosets.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform selections in paired distinct double cosets.",
        H("Paired Double Cosets"),
        Blocks(
            Paragraph(Text("Two distinct double cosets exchanged by the involution have no forbidden points. Cyclic labels on the two row sets give uniform selections up to the full capacity of a row.")),
            Describe.Lean(
                DescribeId.Create("cosetequiv"),
                DeclarationHandle.Create(Prefix + "cosetEquiv"),
                H("cosetEquiv"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Right multiplication by x bijects H with Hx."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("rowtoh"),
                DeclarationHandle.Create(Prefix + "rowToH"),
                H("rowToH"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose a representative of the given row and use right multiplication to identify its coset with H."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("card-double"),
                DeclarationHandle.Create(Prefix + "card_double"),
                H("card_double"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [Fintype G] [inst : Group G] {H : Subgroup G} (x : G), Nat.card ↑(D H x) = Nat.card ↑(Rows H (D H x)) * Nat.card ↥H"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("doubleequiv"),
                DeclarationHandle.Create(Prefix + "doubleEquiv"),
                H("doubleEquiv"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ (x : G), Nonempty (↑(D H x) ≃ ↑(D H (iota α x)))"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("select-paired-cosets"),
                DeclarationHandle.Create(Prefix + "select_paired_cosets"),
                H("select_paired_cosets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {G : Type u_1} [Fintype G] [inst : Group G] {α : G ≃* G}, Function.Involutive ⇑α → ∀ {H : Subgroup G}, AlphaInvariant α H → ∀ {x : G}, D H (iota α x) ≠ D H x → ∀ b ≤ (rightCoset H x \\ omega α).ncard, RowSelection H (iota α) (D H x ∪ D H (iota α x)) (D H x ∪ D H (iota α x)) b"))),
                DescribeRole.Theorem))));
}
