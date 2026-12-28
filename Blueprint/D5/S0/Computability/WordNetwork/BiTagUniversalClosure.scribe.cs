using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagUniversalClosureDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/BiTagUniversalClosure.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite-support witness bounds executable discovery of native control labels.",
        H("Discovering the native interpreter labels"),
        Blocks(
            Paragraph(Text("A finite-support theorem bounds the labels reachable from the native start. Discover them by following the actual transitions over all numbered alphabet cells, using executable structural equality to avoid repeated labels. The resulting list contains the start label and is closed under every local transition.")),
            Theorem("decode_right_list", "Decode the numbered right tape",
                "Decoding any blank-extended tape made from a finite list of numbered symbols gives "
                + "the same blank-extended tape as applying the inverse alphabet equivalence to each "
                + "member of the list."),
            Theorem("numbered_evaluation", "The numbered interpreter gives the same partial tape",
                "For every interpreter syntax and query number, start the numbered machine at the "
                + "discovered start label. Decode the entire inclusive right tape of its partial "
                + "evaluation. The result equals the original native single-tape evaluation, including "
                + "its domain of termination."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("bitaguniversalclosure-" + name.Replace('_', '-').Replace('.', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
