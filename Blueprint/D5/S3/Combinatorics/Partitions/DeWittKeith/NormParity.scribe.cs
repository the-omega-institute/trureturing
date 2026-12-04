using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.DeWittKeith;

internal sealed class NormParityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Partitions/DeWittKeith/NormParity.";
    private static readonly LibraryNoteRef DeWittKeith = LibraryNoteRef.Create("D5/L/ArithUnits/dewittkeith2025twosizes");
    private static readonly LibraryNoteRef Keith = LibraryNoteRef.Create("D5/L/ArithUnits/keith2016smallnumber");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "NormParity for the rank-parity conjecture for partitions into two part sizes.",
        H("NormParity"),
        Blocks(
            Describe.Lean(DescribeId.Create("norm-three"), DeclarationHandle.Create(Prefix + "normRep_card_three_mul"),
                H("Norm three"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DeWittKeith, Keith),
                Blocks(Paragraph(Text("For odd q with q not divisible by three and q nonsquare, the number of positive representations of 3q by x squared plus twice y squared is exactly twice the number at q. Multiplication by the conjugate factors of three gives a partition of the signed representations according to their residues modulo three. The nonzero coordinate hypotheses allow division by the four sign choices."))), DescribeRole.Theorem)
        )));
}
