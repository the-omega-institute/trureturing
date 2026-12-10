using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers;

internal sealed class CefsWrightCorrespondenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/WrightCorrespondence";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/cherneichhornfusellers2026pdobijection");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Charged Young diagrams and the four-block charge transform.",
            "evidence-not-specified-by-formal-manifest"),
        H("Wright coordinates and the four-block transform"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cefs-wrightcorrespondence-wrightequiv"),
                DeclarationHandle.Create(Module + ".wrightEquiv"), H("Particles and holes as a charged Young diagram"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("A configuration has finitely many occupied nonnegative positions and finitely many holes among "
                        + "the negative positions. The charge c is the number of particles minus the number of holes. With "
                        + "a cutoff K covering every hole, shift the occupied positions at or above -K by K and decode the "
                        + "resulting finite beta set. It has K+c entries. In the inverse, pad the diagram to a length K+c "
                        + "that fits all rows, then read particles and holes from the shifted beta set. The occupied "
                        + "positions in decreasing order are the row lengths plus c-1-i for zero-based row index i."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cefs-wrightcorrespondence-positionweight-eq"),
                DeclarationHandle.Create(Module + ".positionWeight_eq"), H("The weight in Wright coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Twice the sum of the particle positions and positive hole indices, minus twice the diagram "
                        + "area, is c(c-1). Thus when the positive and negative row entries use offsets a and -a modulo "
                        + "four, their total weight is four times the diagram area plus 2c squared plus (a-2)c."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cefs-wrightcorrespondence-transform-papercharges"),
                DeclarationHandle.Create(Module + ".transform_paperCharges"), H("The charge transform exchanges the source parameters"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("For an even total T the transform replaces the ith charge by T/2 minus the charge at position "
                        + "5-i, with positions starting at one. In the source coordinates (-2i-j+k+l, k-j, l-j, j), this "
                        + "exchanges i and j. Keeping all four diagrams fixed gives an involution preserving the sum of "
                        + "squares and the sum of the last two charges. The transformed offsets are (0,2,2,2) in place of "
                        + "(1,1,1,3)."))),
                DescribeRole.Theorem))));
}
