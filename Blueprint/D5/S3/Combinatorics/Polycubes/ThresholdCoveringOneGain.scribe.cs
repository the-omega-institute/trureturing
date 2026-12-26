using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdCoveringOneGainDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdCoveringOneGain";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A covering pair excludes a tied pair with one gained axis.",
        H("One gained intersection axis"),
        Blocks(
            Describe.Lean(DescribeId.Create("covering-one-gain-excludes-opposite-optima"),
                DeclarationHandle.Create(Module + ".covering_one_gain_excludes_opposite_optima"),
                H("One gained axis excludes opposite-parity minima"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. Let two minimal winning anchors cover k axes with common core K. Two distinct minimal winners intersect in K and one axis outside it. They cannot have equal row-size parity opposite to both anchors and attain the global minimum k+r|K| for positive r. If both private parts are singletons, the singleton-carrier obstruction applies. If exactly one is a singleton, use the smaller-witness obstruction. Larger private parts use a crossed replacement, or a trade whose cost forces the replacement to retain the core."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringExchanges")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdSevenCommonAxes")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdComplementRows"))
        ]));
}
