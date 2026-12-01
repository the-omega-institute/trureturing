using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.AdjacencyProduct;

internal sealed class HermanMiraftabPackingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/AdjacencyProduct/HermanMiraftabPacking";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/hermanmiraftab2025cayleyfactorization");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact constants for injective multiplication on two arbitrary subsets of any finite group.",
        H("Prescribed-size product packings in finite groups"),
        Blocks(
            Paragraph(Text("Open Problem 6 in Section 5, page 20 of arXiv:2512.17110v1 gives the representation-count condition for subsets of a finite group. Here S and T are arbitrary subsets and may contain the identity. Section 2 states a standing inverse-closure convention for S, T and U. The inverse-closed interpretation and the identity-free asymptotic question in Problem 7 lie outside the statements below.")),
            Paragraph(Text("Write n for the order of G and N(S,T,z) for the cardinality of the set of ordered pairs (s,t) in S × T with st = z. The condition on N is equivalent to injectivity of multiplication on that Cartesian product. G ranges over all finite groups, including the trivial group, and a and b range over positive integers.")),
            Describe.Lean(
                DescribeId.Create("herman-miraftab-arbitrary-subsets"),
                DeclarationHandle.Create(Module + ".admissible_iff"),
                H("Sharp range for the arbitrary-subset display"),
                StatementSource.FromAuthor(Statement(bounded: false)),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For c < 2, the bound ab ≤ c√n implies ab < 2√n ≤ n + 1. Since ab is an integer, ab ≤ n, and both sizes are individually feasible. The bounded-size theorem applies because 2 < 4/√3.")),
                    Paragraph(Text("At c = 2, the trivial group and sizes (1,2) satisfy the product bound, but a two-element subset cannot exist. The same obstruction works for every larger c. The admissible constants have supremum 2 and no maximum."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("herman-miraftab-2025-problem-6-arbitrary-subsets"),
                    ResolutionKind.Proved)),
            Describe.Lean(
                DescribeId.Create("herman-miraftab-feasible-sizes"),
                DeclarationHandle.Create(Module + ".admissibleBounded_iff"),
                H("Sharp range with feasible sizes"),
                StatementSource.FromAuthor(Statement(bounded: true)),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Fix a nonempty set A of size a and choose an inclusion-maximal disjoint family of right translates Aβ with β in B. Every Ax intersects one of these translates, so G = (A⁻¹A)B. All diagonal inverse products give the identity, and the off-diagonal pairs contribute at most a(a − 1) elements. Thus n ≤ (a(a − 1) + 1)|B|, and any b translates suffice when n > (b − 1)(a(a − 1) + 1). The covering argument is classical. See Tao, Lemma 3.6, Rodgers and Sahay, Lemma 5, and Hooshmand and Kabenyuk, Section 2.1.")),
                    Paragraph(Text("A singleton factor can be the identity. Inversion swaps the order and the prescribed sizes by sending (S,T) to (T⁻¹,S⁻¹). For 2 ≤ a ≤ b the integer estimate 16(b − 1)(a(a − 1) + 1) ≤ 3a²b² gives the packing threshold because ab < (4/√3)√n.")),
                    Paragraph(Text("The cyclic group of order three with a = b = 2 meets the size bounds and the product bound at c = 4/√3. Its four ordered pairs cannot inject into a group of order three. The same obstruction works for every larger c, so the supremum is 4/√3 and there is no maximum."))),
                DescribeRole.Theorem))));

    private static Formula Statement(bool bounded)
    {
        Formula c = F.Id("c"), g = F.Id("G"), a = F.Id("a"), b = F.Id("b"), n = F.Id("n");
        Formula s = F.Id("S"), t = F.Id("T"), z = F.Id("z");
        Formula reals = Seq(Mathbb, Grp(F.Id("R")));
        Formula naturals = Seq(Mathbb, Grp(F.Id("N")));
        Formula powerset = new Formula.Apply(Seq(Mathcal, Grp(F.Id("P"))), [g]);
        Formula count = new Formula.Apply(F.Id("N"), [s, t, z]);
        Formula hypotheses = Seq(D(0), Sp, Lt, Sp, a, Sp, Implies, Sp,
            D(0), Sp, Lt, Sp, b, Sp, Implies, Sp);
        if (bounded)
            hypotheses = Seq(hypotheses, a, Sp, Leq, Sp, n, Sp, Implies, Sp,
                b, Sp, Leq, Sp, n, Sp, Implies, Sp);
        Formula cutoff = bounded ? Seq(Frac, Grp(D(4)), Grp(Seq(Sqrt, Grp(D(3))))) : D(2);
        return Disp(Seq(Forall, Sp, c, Sp, InMacro, Sp, reals, Comma, Sp,
            Open, D(0), Sp, Lt, Sp, c, Sp, Land, Sp, Open,
            Forall, Sp, g, Comma, Sp, Forall, Sp, a, Comma, b, Sp, InMacro, Sp, naturals, Comma, Sp,
            hypotheses,
            a, b, Sp, Leq, Sp, c, Sqrt, Grp(n), Sp, Implies, Sp,
            Exists, Sp, s, Comma, t, Sp, InMacro, Sp, powerset, Comma, Sp,
            Lvert, Sp, s, Rvert, Sp, Eq, Sp, a, Sp, Land, Sp,
            Lvert, Sp, t, Rvert, Sp, Eq, Sp, b, Sp, Land, Sp,
            Forall, Sp, z, Sp, InMacro, Sp, g, Comma, Sp, count, Sp, Leq, Sp, D(1),
            Close, Close, Sp, Iff, Sp,
            Open, D(0), Sp, Lt, Sp, c, Sp, Land, Sp, c, Sp, Lt, Sp, cutoff, Close));
    }
}
