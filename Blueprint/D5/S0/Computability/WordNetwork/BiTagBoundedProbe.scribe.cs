using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagBoundedProbeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/BiTagBoundedProbe.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Numeric bounded-evaluation results drive a concrete universal search instruction.",
        H("A bounded result as a search instruction"),
        Blocks(
            Paragraph(Text("The bounded evaluator of the encoded numerical program on zero produces either no result or a number. Encode absence by zero and a returned number by its successor, so a successful zero output is distinct from exhaustion.")),
            Theorem("probe_spec", "Build the two search branches from the scalar result",
                "Suppose a list program computes the encoded bounded result on every pair of budget "
                + "and query. The constructed probe returns the stop indicator and decoded value on "
                + "success, or the continuation indicator, incremented budget and original query on "
                + "exhaustion."),
            Theorem("interpreter_correct", "Use the probe in the universal interpreter",
                "The same hypothesis on the bounded body makes the assembled search program a "
                + "universal interpreter of the numerical code. The equality is of partial evaluations, "
                + "so it retains both values and undefined queries."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("bitagboundedprobe-" + name.Replace('_', '-').Replace('.', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
