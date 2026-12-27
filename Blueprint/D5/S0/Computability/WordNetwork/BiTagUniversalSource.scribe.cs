using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagUniversalSourceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/BiTagUniversalSource.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed partial recursive interpreter has a single-tape realization with exact output.",
        H("A fixed universal source on a single tape"),
        Blocks(
            Theorem("fixed_single_tape", "The universal source preserves partial results",
                "Encode the source code composed with its constant argument. The fixed interpreter "
                + "reads that code number as input. The stack machine, one-tape simulation, and "
                + "Post-Turing machine have the same halting domain. On halt the main track "
                + "contains the reversed, terminated binary encoding of the actual result. "
                + "One finite set of control labels contains the start and is closed under "
                + "all local transitions."),
            Theorem("decode_output", "Reading the terminal main track",
                "Project the main component of each cell, including the marked bottom cell. "
                + "Read through the first absent component, reverse the result, and decode the "
                + "binary digits followed by the terminator. Zero has only the terminator. "
                + "One has a one digit and the terminator."),
            Theorem("exact_query", "A query preserves the source partial result",
                "For every submitted numerical program and natural-number argument, decoding "
                + "the query code and evaluating it at zero gives the same partial result as "
                + "evaluating the submitted program at that argument."),
            Theorem("native_observation", "The native tape preserves every numerical query",
                "For every list code satisfying the universal evaluation law and every natural "
                + "query number, the partial native evaluation projected to the main track "
                + "equals the reversed, terminated binary encoding of the decoded numerical "
                + "program evaluated at zero. Definedness agrees on the whole domain."),
            Theorem("source_support", "The translated control support is closed",
                "For every list code, its compiled single-tape machine starts in the specified finite set. "
                + "From any label in the set, a defined transition on any scanned symbol stays in it."),
            Theorem("fixed_code", "A fixed list code evaluates all numerical queries",
                "There exists one list code whose partial evaluation on each singleton numeric query "
                + "is exactly the singleton result of the decoded numerical program evaluated at zero."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("bitag-universal-source-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
