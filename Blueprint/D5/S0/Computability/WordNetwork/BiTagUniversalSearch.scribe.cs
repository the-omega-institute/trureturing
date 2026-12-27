using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagUniversalSearchDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/BiTagUniversalSearch.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A bounded evaluator expressed as syntax yields a fixed interpreter by executable increasing search.",
        H("Increasing search with bounded probes"),
        Blocks(
            Paragraph(Text("The probe receives two numbers: the budget and the encoded query. An exhausted probe returns a continuation carrying the next budget and the same query. A successful probe returns a stop indicator followed by its value. The search begins at budget zero.")),
            Theorem("from_probe_universal", "An exact universal search from a correct probe",
                "If the probe satisfies this specification for every bound and code number, the fixed "
                + "composition using its iteration computes the original partial numerical result on "
                + "every query. Each returned value is justified by a bounded evaluation. Conversely "
                + "any defined value occurs at some bound, and increasing search reaches it. An "
                + "undefined numerical evaluation gives no returned result."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("bitaguniversalsearch-" + name.Replace('_', '-').Replace('.', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
