using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Nadler;

internal sealed class NadlerProfilesDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Nadler/NadlerProfiles.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/nadler2026adjacency");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Future walk counts through the adjacency radius separate Nadler's realizable profiles, "
        + "and the horizon is sharp.",
        H("Future counts of Nadler's active profiles"),
        Blocks(
            Paragraph(Text("For every positive radius m, Theorem 2 says “Moreover, every realizable "
                + "profile already occurs in” the admissible family at permutation length m + 1. "
                + "Theorem 4 assigns the dead state initial weight one. Corollary 6 gives positivity "
                + "of the initial vector, and Corollary 4 gives 2^(m+1) − m − 1 states including the dead state.")),
            Definition("IsMex", "Minimum excluded deficit",
                "The value x is absent from the list, and every natural number below x occurs in it. "
                + "This expresses Definition 5."),
            Definition("PaperProfile", "Realizable profiles",
                "Each deficit is below m. The list is strictly increasing, including the empty list "
                + "for the dead state, or consists of a nonempty strictly increasing prefix followed "
                + "by its minimum excluded value strictly below the last prefix entry. This expresses "
                + "Definition 2 and Theorem 2. Distinctness implies that the length is at most m."),
            Definition("paperChild", "Successor under insertion",
                "The legal sites j range from zero to one less than the profile length. At the front "
                + "site, prepend zero to all old deficits after incrementing them. At an internal site, "
                + "increment the first j old deficits and append zero. Stop just before the first "
                + "entry equal to m, as in Definitions 3 and 4."),
            Definition("paperWalks", "Future walk counts",
                "Time zero has count one. At each later time sum the preceding counts from the "
                + "children indexed by the legal sites. The dead state has no sites. These counts "
                + "are the entries of the transfer matrix raised to the walk length acting on "
                + "the vector of ones in Theorem 5."),
            Node("live", "Lengths below a deficit threshold", DescribeRole.Definition,
                AssessedProvenance.FromRepo(Source),
                "Take the length of the longest initial segment whose deficits are strictly below b."),
            Node("paper_walks_prefix_iff", "Equality of count prefixes", DescribeRole.Theorem,
                AssessedProvenance.FromRepo(Source),
                "For k from zero through m, equality of counts through time k is equivalent to "
                + "equality of the first k threshold lengths, in order from m downwards. For b "
                + "positive and at most m, let a be the old length below b − 1. The new length "
                + "below b is 1 + a at the front, j + 1 at an internal site j ≤ a, and a at any "
                + "other internal site. This is nondecreasing in a, with a strict increase at the "
                + "front. Once the parent lengths agree, the same sites contribute on both sides."),
            Node("paper_bounded_equivalence_iff", "The future-count classes are singletons",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                "The full threshold vector recovers the length and each running maximum. Every "
                + "nonterminal deficit sets a new maximum. If the last maximum is unchanged, the "
                + "last deficit is the minimum excluded value of the preceding list. Distinct "
                + "profiles therefore differ at a positive time at most m. Equality at every time "
                + "also characterizes profile equality. Corollary 4 yields 2^(m+1) − m − 1 classes. "
                + "Section 9.1's question about the minimum size of a representation of the scalar "
                + "counting sequence remains open here.",
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("nadler-2026-profile-future-count-equivalence"), ResolutionKind.Proved)),
            Node("paper_sharp", "Sharpness of the horizon", DescribeRole.Theorem,
                AssessedProvenance.FromRepo(Source),
                "For m at least two, the singleton deficits 1 and 0 are both realizable. Their counts "
                + "agree below m, and the count from deficit 1 is smaller at time m. At radius one, "
                + "the dead state and singleton deficit 0 first differ at time one."))));

    private static DocumentBlock Definition(string name, string title, string prose) =>
        Node(name, title, DescribeRole.Definition, AssessedProvenance.FromLiterature(Source), prose);

    private static DocumentBlock Node(string name, string title, DescribeRole role,
        AssessedProvenance provenance, string prose,
        OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
            DescribeId.Create("nadler-profiles-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Root + name), H(title), Statement(name),
            provenance, Blocks(Paragraph(Text(prose))), role, openProblemResolutionClaim: resolution);

    private static StatementSource Statement(string name) => name switch
    {
        "paper_walks_prefix_iff" => StatementSource.FromAuthor(Disp(PrefixStatement())),
        "paper_bounded_equivalence_iff" => StatementSource.FromAuthor(Disp(BoundedStatement())),
        "paper_sharp" => StatementSource.FromAuthor(Disp(SharpStatement())),
        _ => StatementSource.WithoutFormula()
    };

    private static Formula PrefixStatement()
    {
        var index = V("s");
        var threshold = Seq(M, Minus, index);
        var lengths = All("s", Nat, ImpliesIf(Seq(index, Lt, K),
            Equal(Call("live", threshold, Xs), Call("live", threshold, Ys))));
        var equivalence = Seq(Par(CountAgreement(K)), Iff, Sp, Par(lengths));
        return All("m", Nat, All("xs", Profiles, All("ys", Profiles, All("k", Nat,
            ImpliesIf(Seq(K, Le, Sp, M), Profile(Xs), Profile(Ys), equivalence)))));
    }

    private static Formula BoundedStatement()
    {
        var equivalence = Seq(Par(CountAgreement(M)), Iff, Sp, Equal(Xs, Ys));
        return All("m", Nat, All("xs", Profiles, All("ys", Profiles,
            ImpliesIf(Seq(D(0), Lt, M), Profile(Xs), Profile(Ys), equivalence))));
    }

    private static Formula SharpStatement()
    {
        var one = Singleton(1);
        var zero = Singleton(0);
        var earlier = All("t", Nat, ImpliesIf(Seq(T, Lt, M), Equal(Walks(T, one), Walks(T, zero))));
        var sharp = Seq(Profile(one), Land, Sp, Profile(zero), Land, Sp, Par(earlier),
            Land, Sp, Seq(Walks(M, one), Lt, Walks(M, zero)));
        return All("m", Nat, ImpliesIf(Seq(D(1), Lt, M), sharp));
    }

    private static Formula CountAgreement(Formula horizon) =>
        All("t", Nat, ImpliesIf(Seq(T, Le, Sp, horizon), Equal(Walks(T, Xs), Walks(T, Ys))));

    private static Formula ImpliesIf(params Formula[] clauses)
    {
        var result = clauses[^1];
        for (var i = clauses.Length - 2; i >= 0; --i)
            result = Seq(clauses[i], Implies, Sp, result);
        return result;
    }

    private static Formula V(string name) => F.Id(name);
    private static Formula M => V("m");
    private static Formula K => V("k");
    private static Formula T => V("t");
    private static Formula Xs => V("xs");
    private static Formula Ys => V("ys");
    private static Formula Nat => Seq(Mathbb, Grp(V("N")));
    private static Formula Profiles => Call("List", Nat);
    private static Formula Profile(Formula xs) => Call("PaperProfile", M, xs);
    private static Formula Walks(Formula time, Formula xs) => Call("paperWalks", M, time, xs);
    private static Formula Singleton(byte n) => Seq(OpenBracket, D(n), CloseBracket);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(V(name))), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
}
