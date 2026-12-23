using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.DeWittKeith;

internal sealed class MixedSizeParityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Partitions/DeWittKeith/MixedSizeParity.";
    private static readonly LibraryNoteRef DeWittKeith = LibraryNoteRef.Create("D5/L/ArithUnits/dewittkeith2025twosizes");
    private static readonly LibraryNoteRef Keith = LibraryNoteRef.Create("D5/L/ArithUnits/keith2016smallnumber");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "MixedSizeParity for the rank-parity conjecture for partitions into two part sizes.",
        H("MixedSizeParity"),
        Blocks(
            Describe.Lean(DescribeId.Create("norm-representations"), DeclarationHandle.Create(Prefix + "NormRep"),
                H("Norm representations"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DeWittKeith, Keith),
                Blocks(Paragraph(Text("NormRep M consists of positive natural pairs (x,y) satisfying x squared plus twice y squared equals M."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("total-from-norm"), DeclarationHandle.Create(Prefix + "total_mod_four_of_normRep"),
                H("Total from norm"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(DeWittKeith, Keith),
                Blocks(Paragraph(Text("For odd M, if the positive norm-representation count is even and the proposed-even count at 2M is divisible by four, the unrefined count at 2M is divisible by four. Mixed-size tuples are oriented by size parity, and exchange involutions reduce the required parity to fixed positive norm representations. This supplies a kernel proof route to the total congruences of Keith."))), DescribeRole.Theorem)
        )));
}
