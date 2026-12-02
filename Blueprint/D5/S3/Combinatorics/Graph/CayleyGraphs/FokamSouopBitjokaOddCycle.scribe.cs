using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class FokamSouopBitjokaOddCycleDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/fokamsouopbitjoka2026isometriccayley");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every odd modulus satisfies the cyclic interval lemma. An odd cycle of order m has least isometric binary Cayley host dimension m − 1.",
        H("Fokam Souop–Bitjoka Conjecture 1"),
        Blocks(
            Describe.Lean(DescribeId.Create("cyclic-window"), DeclarationHandle.Create(Prefix + "window"),
                H("Cyclic interval"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The interval W(i, ℓ) consists of the residues i + j modulo m for integers 0 ≤ j < ℓ. "
                    + "Its cardinality is ℓ when 0 ≤ ℓ ≤ m."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("binary-cayley-embedding"),
                DeclarationHandle.Create(Prefix + "AdmitsBinaryEmbedding"),
                H("Isometric binary Cayley embedding"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "A dimension k is admissible if some connection set in the k-dimensional binary vector space admits "
                    + "an injective vertex map preserving every pairwise shortest-walk distance. The host graph is the simple "
                    + "additive Cayley graph for that connection set. An unreachable pair has extended distance infinity."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("binary-cayley-minimum"),
                DeclarationHandle.Create(Prefix + "binaryMinDimension"),
                H("Minimum admissible dimension"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The dimension is the infimum in the natural numbers over all admissible dimensions. "
                    + "For the cycles in the theorem the infimum is attained."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("odd-cycle-binary-cayley-exact"),
                DeclarationHandle.Create(Prefix + "result"), H("Cyclic intervals and the exact minimum"),
                StatementSource.FromAuthor(Disp(ResultStatement())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every odd modulus m and every nonempty proper subset X of its residues, some cyclic interval W "
                        + "satisfies the strict symmetric-difference inequality in the first clause. For every odd m at least three, "
                        + "the minimum binary Cayley dimension of the simple cycle Cₘ is m − 1.")),
                    Paragraph(Text("For m = 2d + 1, if neither a window of length d nor its complement satisfies the inequality, "
                        + "the two bounds force the count of elements of X in the window to be |X| divided by two and rounded down. "
                        + "Sliding the window one position forces equal membership at the entering and leaving residues. "
                        + "Since d and m are coprime, membership is constant.")),
                    Paragraph(Text("In any isometric binary Cayley embedding, the cyclic interval inequality turns a proper nonempty "
                        + "zero-sum subset of edge steps into a walk shorter than the distance between the interval endpoints. "
                        + "Thus the subset sums on any m − 1 edge indices are distinct, giving at least 2^(m − 1) host vertices.")),
                    Paragraph(Text("Use m − 1 coordinate steps and one all-ones step to attain this dimension, with vertex labels "
                        + "given by their prefix sums. Reducing any host walk to a subset of steps leaves its endpoint difference "
                        + "unchanged and cannot increase its length. The two subsets giving that difference are the two complementary "
                        + "cycle arcs, so the shortest host walk has the cycle distance."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("fokam-souop-bitjoka-2026-odd-cycle-binary-cayley"), ResolutionKind.Proved)))));

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

    private static Formula ResultStatement()
    {
        Formula m = F.Id("m"), x = F.Id("X"), i = F.Id("i"), l = F.Id("l");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var residues = new Formula.Subscript(Seq(Mathbb, Grp(F.Id("Z"))), m);
        var window = new Formula.Apply(F.Id("W"), [i, l]);
        var size = Card(window);
        var shorter = Seq(Card(Seq(window, Sp, Delta, Sp, x)), Sp, Lt, Sp,
            new Formula.Apply(Min, [size, Seq(m, Sp, Minus, Sp, size)]));
        var properNonempty = Seq(x, Sp, Neq, Sp, Emptyset, Sp, Land, Sp, x, Sp, Neq, Sp, residues);
        var intervals = All("m", nat, Seq(Apply("Odd", m), Sp, Rightarrow, Sp,
            All("X", Apply("Finset", residues), Seq(Open, properNonempty, Close, Sp, Rightarrow, Sp,
                Some("i", residues, Some("l", nat, Seq(l, Sp, Le, Sp, m, Sp, Land, Sp, shorter)))))));
        var cycle = new Formula.Subscript(F.Id("C"), m);
        var minimum = new Formula.Apply(new Formula.Subscript(F.Id("k"), Min), [cycle]);
        var dimension = All("m", nat, Seq(Open, D(3), Sp, Le, Sp, m, Sp, Land, Sp, Apply("Odd", m),
            Close, Sp, Rightarrow, Sp, minimum, Sp, Eq, Sp, m, Sp, Minus, Sp, D(1)));
        return new Formula.Aligned([Seq(Open, intervals, Close), Seq(Land, Sp, Open, dimension, Close)]);
    }
}
