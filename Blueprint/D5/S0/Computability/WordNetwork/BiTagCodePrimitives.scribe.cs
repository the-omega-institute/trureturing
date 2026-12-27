using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagCodePrimitivesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/BiTagCodePrimitives.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "List-code operations and their exact partial evaluation equations.",
        H("List-code operations for the concrete numerical interpreter"),
        Blocks(
            Paragraph(Text("The numerical interpreter uses list-code primitives to select and assemble "
                + "registers, conditionally continue execution and start a primitive recursion. The "
                + "following equations use partial evaluation, so composed computations retain their "
                + "definedness requirements.")),
            Theorem("eval_comp", "Composition",
                "For any two codes and any input list, evaluation of their composition is partial "
                + "binding of the second code's result into evaluation of the first code."),
            Theorem("eval_cons", "Construct a list with a newly computed head",
                "For any two codes and input list, evaluating the cons code binds the two partial "
                + "evaluations, using the first result's defaulted head followed by the second result."),
            Theorem("evaluate_drop", "Drop registers",
                "For any natural index and input list, the drop code returns the result of dropping "
                + "that many elements from the input."),
            Theorem("evaluate_get", "Read one register",
                "For every natural index and input list, the get code returns the singleton of "
                + "the defaulted first element of the list after dropping the index."),
            Theorem("evaluate_literal", "A literal register value",
                "For every natural number and every input list, its literal code returns that "
                + "number in a singleton list."),
            Theorem("evaluate_fields", "Evaluate and assemble the register fields",
                "For arbitrary lists of codes and values, suffix code, input and suffix result, "
                + "if each code evaluates on the input to its corresponding singleton and the "
                + "suffix evaluates to the specified result, the fields code returns the values "
                + "followed by that suffix result."),
            Theorem("choose_zero_result", "Select the zero branch",
                "For arbitrary test and branch codes and input, if the test returns a singleton "
                + "zero, evaluation of the conditional code is exactly evaluation of its zero "
                + "branch on that input."),
            Theorem("choose_succ_result", "Select the successor branch",
                "For arbitrary test and branch codes, input and natural number, if the test "
                + "returns a singleton successor, evaluation of the conditional code is exactly "
                + "evaluation of its positive branch on that input."),
            Theorem("evaluate_prec_zero", "Begin primitive recursion at zero",
                "For any base and body codes, input list and value, if the base code on that "
                + "input returns the singleton value, evaluating their primitive recursion on "
                + "the input prefixed by zero returns the same singleton."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("bitagcodeprimitives-" + name.Replace('_', '-').Replace('.', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
