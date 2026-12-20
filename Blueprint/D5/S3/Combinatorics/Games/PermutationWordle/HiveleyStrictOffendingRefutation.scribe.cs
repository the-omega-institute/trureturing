using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Games.PermutationWordle;

internal sealed class HiveleyStrictOffendingRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Games/PermutationWordle/HiveleyStrictOffendingRefutation";
    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/Computability/hiveley2026repetition");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At length four, CSL and the top component (12)(34) each have four offending secrets.",
        H("A tie in the number of offending permutations"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Module + ".claim"),
                H("Hiveley's strict comparison conjecture"), StatementSource.FromAuthor(Disp(Claim())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "LegalTop(n) consists of derangements of the n positions. A top component is fixed "
                    + "throughout a run and used when every position is wrong. At smaller sizes the "
                    + "component right-shifts the items among the wrong positions in increasing order, "
                    + "and each correct entry is locked. The component sends an item to its destination, "
                    + "so the next guess reads each wrong position from its inverse image. "
                    + "CSL(n) uses a left shift as its top component. Starting from the identity guess, "
                    + "a secret is offending if some position displays the same incorrect value at two "
                    + "distinct guess times. The offenderCount of a top component is the cardinality "
                    + "of its set of offending secret permutations. "
                    + "Section 4 conjectures that the CSL count strictly exceeds every competing count "
                    + "at the same length for all lengths at least four.")))),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Module + ".result"),
                H("An equal-count competitor at length four"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The legal top component (12)(34) differs from CSL. Among the 24 secrets of length "
                    + "four, CSL repeats by guess three on 2413, 3142, 3421 and 4312. The strategy with "
                    + "top component (12)(34) repeats by guess three on 3412, 3421, 4312 and 4321. "
                    + "Every other secret for the respective strategy is solved by guess four and has "
                    + "no incorrect repetition through guess four. A solved guess stays equal to the "
                    + "secret at all later times because every position is locked. Both unrestricted "
                    + "counts are therefore four, which refutes the strict comparison."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hiveley-2026-strict-offending-permutations"), ResolutionKind.Refuted)))));

    private static Formula Claim()
    {
        var n = F.Id("n");
        var p = F.Id("p");
        var csl = Call("CSL", n);
        return Seq(F.Id("claim"), Eq, Par(All(n, Seq(Mathbb, Grp(F.Id("N"))),
            Seq(D(4), Leq, Sp, n, Implies, Sp, All(p, Call("LegalTop", n),
                Seq(p, Neq, Sp, csl, Implies, Sp,
                    Call("offenderCount", p), Lt, Call("offenderCount", csl)))))));
    }

    private static Formula Par(Formula body) => Seq(Open, body, Close);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, Par(Seq(variable, Colon, type)), Comma, Sp, body);
}
