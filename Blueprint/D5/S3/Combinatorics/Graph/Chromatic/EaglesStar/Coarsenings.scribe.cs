using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic.EaglesStar;

internal sealed class CoarseningsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coarsenings";
    private static readonly LibraryNoteRef Eagles = LibraryNoteRef.Create("D5/L/Algebra/eagles2022hchromatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coarsening sums factor over connected constraint blocks.",
        H("Coarsening of the color partition"),
        Blocks(
            Describe.Lean(DescribeId.Create("starpowercoeff-eq-coarseningcoefficient"),
                DeclarationHandle.Create(Owner + ".starPowerCoeff_eq_coarseningCoefficient"),
                H("Coefficients by coarsening"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Eagles),
                Blocks(Paragraph(Text("Group the links that impose equality by their connected components. The signed contributions then factor over the blocks of the coarsened color partition."))),
                DescribeRole.Theorem))));
}
