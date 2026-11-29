using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class GreatestTreeObstructionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Rewriting/mukherjeeray2026greatesttree");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Above an explicit order threshold, every tree with a fixed number of leaves admits a "
        + "competitor with more connected zero forcing sets at some cardinality.",
        H("No coefficientwise greatest tree for sufficiently large order"),
        Blocks(
            Describe.Lean(DescribeId.Create("greatest-tree-obstruction-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The coefficient comparison"),
                StatementSource.FromAuthor(ClaimFormula()), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Mukherjee and Ray ask this question in the first sentence of Conjecture 6.1 "
                    + "on printed page 24 of arXiv:2611.10985v2. The later qualitative clause "
                    + "on the growth of incomparable maximal elements remains open.")),
                Paragraph(Text(
                    "For each natural number p at least five and order n at least p times "
                    + "choose(p, 2) plus one, every finite simple tree T on n vertices with p "
                    + "degree-one vertices has a finite simple tree U on n vertices with p degree-one "
                    + "vertices and a natural number i such that U has strictly more connected zero "
                    + "forcing sets of size i than T. Trees(n, p) represents this class of finite graphs. "
                    + "The function z gives the connected zero forcing coefficient."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("greatest-tree-obstruction-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Two witnesses exclude a greatest tree"),
                StatementSource.FromAuthor(ClaimFormula()), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Every connected zero forcing set contains the subtree spanned by the "
                        + "branching vertices. The components outside this subtree are pendant paths, "
                        + "one per leaf. A connected set containing the subtree takes a prefix of "
                        + "each path. If there are at least two branching vertices, the product of "
                        + "the prefix counts has sum of factors at most n plus p minus two.")),
                    Paragraph(Text(
                        "A positive integer product is maximized by balanced factors. Starting with "
                        + "a maximizing tuple at sum n plus p minus two, increment a smallest factor "
                        + "to build the balanced spider's tuple of prefix counts. The union bound for "
                        + "two empty prefixes gives a strictly smaller loss than the gain from this "
                        + "increment under the stated threshold. The spider therefore exceeds every "
                        + "tree with multiple branching vertices in the total number of connected "
                        + "zero forcing sets and at some coefficient.")),
                    Paragraph(Text(
                        "A tree with exactly one branching vertex is a spider. By Brimkov's spider "
                        + "formula its degree-p coefficient is p. For a tree with two adjacent "
                        + "centers carrying two and p minus two legs, the degree-p sets contain both "
                        + "centers and the first vertices of all legs except one at each center. "
                        + "The resulting coefficient 2 times (p minus two) is strictly larger than p."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mukherjee-ray-greatest-tree"), ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula ClaimFormula()
    {
        Formula p = F.Id("p");
        Formula n = F.Id("n");
        Formula t = F.Id("T");
        Formula u = F.Id("U");
        Formula i = F.Id("i");
        Formula naturals = Seq(Mathbb, Grp(F.Id("N")));
        Formula family = Call("Trees", n, p);
        Formula product = new Formula.Binary(p, FormulaBinaryOperator.Multiply, Call("choose", p, D(2)));
        Formula threshold = new Formula.Binary(product, FormulaBinaryOperator.Add, D(1));
        Formula hypotheses = Seq(D(5), Sp, Le, Sp, p, Sp, Land, Sp, threshold, Sp, Le, Sp, n);
        Formula strict = new Formula.Relation(Call("z", t, i), FormulaRelationOperator.LessThan, Call("z", u, i));
        return Disp(Seq(Forall, Sp, p, Comma, Sp, n, Sp, InMacro, Sp, naturals, Comma, Sp,
            hypotheses, Sp, Rightarrow, Sp,
            Forall, Sp, t, Sp, InMacro, Sp, family, Comma, Sp,
            Exists, Sp, u, Sp, InMacro, Sp, family, Comma, Sp,
            Exists, Sp, i, Sp, InMacro, Sp, naturals, Comma, Sp, strict));
    }
}
