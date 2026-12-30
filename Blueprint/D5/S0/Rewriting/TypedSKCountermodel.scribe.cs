using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKCountermodelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKCountermodel";

    private static DocumentBlock Result(string id, string name, string title, string detail) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{name}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(detail))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite rooted Kripke model certifies failure of implicational proof search.",
        H("Finite countermodels"),
        Blocks(
            Paragraph(Text(
                "A certificate lists a positive number of numbered worlds, the root, all edges, "
                + "and the world and atom pairs assigned true. The checker tests the world "
                + "bounds, root reachability, the partial order and persistence of atoms. "
                + "At each implication it checks every successor, including the current world "
                + "when the order is reflexive.")),
            Result("checker-sound", "check_sound", "An accepted certificate refutes derivability",
                "The root must force every original hypothesis and fail to force the goal. "
                + "Forcing is persistent under the validated order. Induction on Hilbert "
                + "derivations covers the two combinator schemata and modus ponens, even when "
                + "intermediate formulas lie outside the input subformula list."),
            Result("extracted-valid", "extract_valid", "The extracted model passes the checker",
                "The failure closure uses the distinct input subformulas. It takes precisely the "
                + "canonical contexts containing the projected hypotheses. Inclusion gives edges, "
                + "and the atomic marks give the positive valuations. All successors stay in this "
                + "cone. In the input subformula domain, restricting the worlds preserves forcing. "
                + "There are at most two to the power of the subformula count many worlds."),
            Result("negative-search", "extract_iff_search", "A model is produced exactly on failure",
                "Failure here is the false result of the complete finite search on the original "
                + "context and goal. At the root of the generated model the hypotheses are forced "
                + "and the goal is unforced."))));
}
