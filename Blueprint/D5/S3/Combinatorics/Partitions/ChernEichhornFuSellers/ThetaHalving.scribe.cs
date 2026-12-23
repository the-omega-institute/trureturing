using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers;

internal sealed class CefsThetaHalvingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ThetaHalving";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/cherneichhornfusellers2026pdobijection");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Weight halving and signed charge conservation.",
            "evidence-not-specified-by-formal-manifest"),
        H("Weight halving in the signed model"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cefs-thetahalving-thetahalveequiv"),
                DeclarationHandle.Create(Module + ".thetaHalveEquiv"), H("Half-weight pairs of distinct-part tuples"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("An input consists of two ordinary distinct-part rows and two signed distinct odd-part rows. Set "
                        + "aside the even parts of the ordinary rows. Split their odd parts and the signed rows into four "
                        + "blocks by residues modulo four. The positive offsets are (1,1,1,3) and the negative offsets are "
                        + "their negatives. Apply Wright, retain the four diagrams and transform the charges. Rebuild with "
                        + "offsets (0,2,2,2), discard the possible positive zero and halve the entries. The two ordinary "
                        + "blocks with halved entries of complementary parity supply the first output's ordinary rows. The "
                        + "reserved even parts are halved to supply the second output's ordinary rows.")),
                    Paragraph(Text("The inverse doubles the second output's ordinary rows to recover the reserved even parts. It separates "
                        + "the first output's ordinary rows by parity and doubles the reconstructed block entries. Restore the "
                        + "positive zero exactly when the sum of all four reconstructed block charges, computed with zero absent, is odd. "
                        + "The two output signed charges add to the input charge. The weight of the pair is half of the even input weight."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cefs-thetahalving-decoratedweightequiv"),
                DeclarationHandle.Create(Module + ".decoratedWeightEquiv"), H("Transport to decorated designated partitions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Apply the local signed encoding and Glaisher at weight 2n, then apply the theta equivalence. "
                        + "Decode each component into decorated designated odd partitions. The ordered pair has total "
                        + "weight n, and the sum of its two charges is the input charge. The inverse uses the inverse of "
                        + "each of the same equivalences."))),
                DescribeRole.Definition))));
}
