using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagConcreteEvalnDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/BiTagConcreteEvaln.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A concrete list program evaluates bounded numerical codes using an explicit return stack.",
        H("A concrete bounded numerical evaluator"),
        Blocks(
            Paragraph(Text("The list program evaluates the numerical syntax by a fixed-width return stack. Each frame records the data required to continue the pending call, including the local budget. Its trace follows the constructor cases of the numerical code. Exhaustion is explicitly recorded, including the zero-budget case.")),
            Theorem("bounded_body_correct", "The concrete body computes the exact bounded result",
                "For every budget and code number, the fixed list body returns the singleton "
                + "containing the encoded result of the corresponding bounded numerical evaluation on "
                + "zero. Absence is encoded by zero and a returned value by its successor. The "
                + "statement also applies to budget zero."),
            Theorem("concrete_interpreter_correct", "A fixed code computes the original partial result",
                "Feed the concrete bounded body into the probe and increasing search. The resulting "
                + "fixed code, on the singleton query list, gives exactly the singleton original "
                + "numerical value whenever it is defined, and is undefined whenever that value is "
                + "undefined."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("bitagconcreteevaln-" + name.Replace('_', '-').Replace('.', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
