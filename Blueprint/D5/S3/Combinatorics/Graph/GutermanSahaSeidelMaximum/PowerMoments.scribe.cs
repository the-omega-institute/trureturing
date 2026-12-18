using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.GutermanSahaSeidelMaximum;

internal sealed class PowerMomentsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/PowerMoments.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/gutermansaha2026seidel");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sharp real power-sum bound follows from the first two Seidel moments.",
        H("Sharp power sums from two moments"),
        Blocks(Describe.Lean(DescribeId.Create("seidel-power-sum"),
            DeclarationHandle.Create(Prefix + "power_sum_le"),
            H("The moment bound and its equality criterion"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("Let n ≥ 2 be a natural number, p > 2 a real number and M = n − 1. For a real tuple indexed by Fin n, assume that every coordinate t lies in [0,M], the sum of the coordinates is at least 2M and the sum of their squares is nM. Then the sum of their p-th powers is at most M to the p plus M, with equality exactly when every coordinate lies in {1,M}.")),
                Paragraph(Text("At order two the squared moment forces both coordinates to be one. For M > 1, interpolate x to the p by a quadratic q that matches value and slope at 1 and value at M. Twice applying Rolle between 1 and M shows that the quadratic coefficient a satisfies 2a > p, so the linear coefficient p − 2a is negative.")),
                Paragraph(Text("At any other t in [0,M], subtract a multiple of (x−1)²(x−M) from the interpolation error so that the difference also vanishes at t. Repeated Rolle, using the double zero at 1, identifies six times that multiple with the strictly positive third derivative at a positive point. Thus q strictly majorizes x to the p away from the nodes. For t = 0 the first Rolle step uses continuity at zero and differentiates only at positive points.")),
                Paragraph(Text("Summing q and comparing with the tuple (M,1,…,1) leaves the linear coefficient times the excess of the first moment over 2M. Equality forces each coordinate to be a contact point. Conversely, the contact-point identity t² + M = (M+1)t and the fixed second moment then give first moment exactly 2M."))),
            DescribeRole.Theorem)),
        []));
}
