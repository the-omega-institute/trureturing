using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Separation;

internal sealed class BooleanAnchorExtensionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Observer/Separation/BooleanAnchorExtension.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every Boolean labeling of separated anchors and two additional points has a fixed-block realization. At most one coordinate encoder needs to leave its prescribed family.",
        H("Two-point Boolean extension at separated anchors"),
        Blocks(
            Paragraph(Text("The domain is a full product with finitely many coordinates. Each coordinate has a nonempty family of Boolean encoders that collectively separate every distinct pair of values. Any two distinct anchors are distinguished in two coordinates by every allowed encoder at those coordinates.")),
            Describe.Lean(DescribeId.Create("separated-anchor-two-point-extension"),
                DeclarationHandle.Create(Owner + "two_point_extension"), H("Two-point extension with one free coordinate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Choose one bit function per coordinate and a common Boolean output table. For any Boolean labeling and any two points, these choices can agree with the labeling on the anchor set and both given points. At most one bit function lies outside its coordinate family. The anchor set and coordinate types are arbitrary, and the two points may coincide or already be anchors.")),
                    Paragraph(Text("While choosing coordinate bits, keep points with different labels distinguishable by the chosen bits together with the remaining raw values. If both extra points share respective anchor backgrounds with a coordinate omitted, the remaining constraints concentrate at that coordinate. Otherwise at most one pair needs separation there, so an allowed encoder suffices."))),
                DescribeRole.Theorem)),
        []));
}
