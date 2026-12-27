using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKNormalizationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKNormalization";

    private static DocumentBlock.Describe Theorem(string name, string title, string text) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create($"{Module}.{name}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))),
            DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Leftmost outermost reduction normalizes every simply typed SK term.",
        H("Full normalization of annotated SK terms"),
        Blocks(
            Paragraph(Text("At an application the search tries the root first. If neither root "
                + "rule applies, it searches the function and then the argument. The search "
                + "continues inside arguments of variables and partially applied constants.")),
            Theorem("step_sound", "The selected successor is a contextual step",
                "For any two annotated terms, if the search returns the second on input of "
                + "the first, the original reduction relation connects them in one step. "
                + "The function selects at most one successor even when both sides can reduce."),
            Theorem("step_none_iff", "Failure of the search means full normality",
                "The search returns no successor exactly when no contextual step is possible. "
                + "At an application this excludes a root contraction and every step in "
                + "either subtree."),
            Theorem("step_preserves", "Preservation of the original type",
                "In any finite context, a selected step from a term with a given type yields "
                + "a term of that same type. The original checker agrees with declarative "
                + "typing, and the selected step satisfies the checker preservation theorem."),
            Theorem("terminates", "A finite path to a normal form",
                "For every simply typed term in any finite context, some finite number of "
                + "selected steps reaches a term of the original type with no further step. "
                + "The iteration counts exact steps, so a term already in normal form takes "
                + "zero steps. No bound on the length is assumed."),
            Paragraph(Text("At atomic types reducibility means accessibility under all contextual "
                + "steps. At an arrow type it means that application to every reducible argument "
                + "is reducible at the result type. A variable is reducible at every type in this "
                + "test on raw terms. Testing an arrow on a variable thus gives accessibility "
                + "of the function by restriction to steps on the left.")),
            Paragraph(Text("Variables and saturated K and S terms can take further arguments "
                + "without creating a new contraction at the root. For these heads, reducibility "
                + "of all immediate successors suffices. Induction on the accessibility of the "
                + "arguments handles steps within them. The K contraction returns its first "
                + "argument. The S contraction uses the same reducible argument twice, once "
                + "with each function. Induction on typing then gives accessibility for every "
                + "well-typed term, including open terms.")))));
}
