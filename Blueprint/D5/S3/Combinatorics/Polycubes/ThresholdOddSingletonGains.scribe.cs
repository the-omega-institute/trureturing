using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdOddSingletonGainsDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdOddSingletonGains";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At odd radius, two covering anchors cannot tie two threshold witnesses of the opposite parity when each witness has one private axis.",
        H("Singleton private parts with multiple gains"),
        Blocks(
            Paragraph(Text("The repeated-row pair cost forces both witness sizes to equal |K|+g+1. If the shared witness axes all lie in one anchor, opposite cardinality parity and minimality force both private axes outside that anchor. If the gains split, the sum of the two anchor capacities equals twice the global lower bound. The parity of the anchor sizes rules out equality and forces one capacity strictly below the bound. A weight-dominating exchange then produces a forbidden third incomparable minimal winner.")),
            Describe.Lean(DescribeId.Create("covering-gains-with-singleton-private-parts-odd-radius-excluded"),
                DeclarationHandle.Create(Module + ".covering_gains_with_singleton_private_parts_odd_radius_excluded"),
                H("Odd-radius exclusion with one private axis per witness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use a complete nonempty order of minimal natural threshold winners with at most two membership changes per axis. The covering anchors share K and both have parity opposite to the first witness. The witness intersection L contains K and has |K|+g axes, with g≥2. If r is odd and at least three, k=|K|+(r+1)g+2, and the witness sizes sum to 2(|K|+g+1), then some pair cost lies below k+r|K|. The Lean statement excludes the hypothesis that every pair of winners meets that lower bound."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringExchanges")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringTwoGain")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdComplementRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber"))
        ]));
}
