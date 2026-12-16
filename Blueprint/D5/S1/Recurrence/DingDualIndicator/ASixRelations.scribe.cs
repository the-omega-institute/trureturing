using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingDualIndicator;

internal sealed class DingASixRelationsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingDualIndicator/ASixRelations.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RegularSequences/ding2026reduction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three adjacent selectors generate the polynomial relations of Ding’s modulus-six digit series.",
        H("Polynomial relations of the modulus-six digit series"),
        Blocks(
            Describe.Lean(DescribeId.Create("transition"),
                DeclarationHandle.Create(Prefix + "transition"), H("Digit pencil"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The pencil T(x) is the even matrix plus x times the odd matrix."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("selectors"),
                DeclarationHandle.Create(Prefix + "selectors"), H("Selector pencil"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The pencil H(x) is the left selector minus x times the right selector."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("w-recurrence"),
                DeclarationHandle.Create(Prefix + "W_recurrence"), H("Coordinate recurrence"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The source digit expansions give W(x) = T(x)W(x²) coefficientwise."))),
                DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("selector-series"),
                DeclarationHandle.Create(Prefix + "selector_series"), H("Three relations"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Adjacent selector agreement gives H(x)W(x) = 0."))),
                DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("polynomial-relations"),
                DeclarationHandle.Create(Prefix + "polynomial_relations"), H("Generation at each positive dilation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The 45 selected coefficient tests have rank 45. Appending three unit rows at the omitted coordinates yields a square coefficient test of determinant 96 modulo 101. Subtracting a constant combination of the three selectors fixes these three coordinates and proves completeness through degree one.")),
                    Paragraph(Text("The identity H(x)T(x) = ΠH(x²) exchanges the latter two selector rows. A relation of degree at most D ≥ 2 gives two Cartier sections of degree at most floor((D + 1)/2). Recombining the sections and cancelling T, whose determinant is nonzero, proves completeness in every degree. Residue sections modulo any positive d yield the generators H(xᵈ) for W(xᵈ)."))),
                DescribeRole.Theorem))));
}
