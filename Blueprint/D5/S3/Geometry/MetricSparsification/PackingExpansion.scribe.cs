using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using Fm = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.MetricSparsification;

internal sealed class PackingExpansionDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Geometry/guolizhangzhu2026packing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite metric packing replacement and complement expansion",
        H("Finite metric packing replacement and complement expansion"), Blocks(
        Paragraph(Text("This is the finite counting replacement step in Guo–Li–Zhang–Zhu, Nuclear dimension of uniform Roe algebras, arXiv:2611.18311v1, Lemma 2.4. The source assumes Property A in a countable discrete space of bounded geometry and obtains uniform sparsification through Definition 2.3. Here that finite counting hypothesis is supplied directly, with the same metric space and the same parameters for every finite subset. The resulting conditional theorem includes zero radii and zero multiplicity. In the formula, X is an arbitrary type with its given MetricSpace structure, cov is covered, N is neighborhood, and Max is IsMaximizer; cardinalities and k use natural arithmetic, with k cast to the reals in the radius. This is a formalization of an existing argument, with no originality claim.")),
        Describe.Lean(DescribeId.Create("covered"),
            DeclarationHandle.Create("D5/S3/Geometry/MetricSparsification/PackingExpansion.covered"),
            H("Covered points"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The covered set is the finite union of the actual finite blocks, represented by biUnion. Empty families cover the empty set."))), DescribeRole.Definition),
        Describe.Lean(DescribeId.Create("packing"),
            DeclarationHandle.Create("D5/S3/Geometry/MetricSparsification/PackingExpansion.Packing"),
            H("Finite metric block packing"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Each block is nonempty and contained in Y. Every within-block point pair has distance at most S. Every point pair from two distinct blocks has distance strictly greater than R. The empty family is permitted. The definition contains no expansion conclusion."))), DescribeRole.Definition),
        Describe.Lean(DescribeId.Create("neighborhood"),
            DeclarationHandle.Create("D5/S3/Geometry/MetricSparsification/PackingExpansion.neighborhood"),
            H("Witnessed finite closed neighborhood"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Filter Y by the existence of an actual f in F at distance at most D. This keeps empty F explicit and uses no distance to an empty set."))), DescribeRole.Definition),
        Describe.Lean(DescribeId.Create("maximizer"),
            DeclarationHandle.Create("D5/S3/Geometry/MetricSparsification/PackingExpansion.IsMaximizer"),
            H("Maximum covered cardinality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("A maximizer is an admissible packing whose covered cardinality is at least that of every admissible packing in the same Y with the same R and S."))), DescribeRole.Definition),
        Describe.Lean(DescribeId.Create("exists-maximizer"),
            DeclarationHandle.Create("D5/S3/Geometry/MetricSparsification/PackingExpansion.exists_maximizer"),
            H("Finite attainment"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Apply Finset.exists_max_image to the admissible subfamilies of the powerset of Y. The empty family supplies a candidate. The simultaneous existence theorem chooses this maximum.")))),
        Describe.Lean(DescribeId.Create("every-maximizer-expands"),
            DeclarationHandle.Create("D5/S3/Geometry/MetricSparsification/PackingExpansion.every_maximizer_expands"),
            H("Every maximum has simultaneous complement expansion"),
            StatementSource.FromAuthor(Disp(ExpansionStatement())), AssessedProvenance.FromRepo(Source), Blocks(
            Paragraph(Text("Fix nonnegative real R and S and a natural k, including zero. For every finite Z, assume a packing V in Z satisfies (4k)|Z| ≤ (4k)|cov(V)| + |Z|, with the same R,S,k throughout. For every finite Y, every coverage maximum U and every F contained in Y minus cov(U), the closed witnessed neighborhood at D = 4k(R+S) contains at least k|F| points.")),
            Paragraph(Text("For a hypothetical deficit and positive k, set T(j) = N(Y,j(R+S),F). Nested-shell cardinal equalities give j < 4k with 4|T(j+1) minus T(j)| < |F|. Sparsify T(j). Retain exactly those old blocks whose every point has distance greater than R from every inserted covered point; delete the other old blocks and form the actual union of inserted and retained blocks.")),
            Paragraph(Text("For a deleted block, actual witnesses a and v satisfy dist(a,v) ≤ R. Its diameter bound and an actual f in F witnessing the neighborhood membership of v give dist(z,f) ≤ S+R+j(R+S) for each deleted point z, by two applications of the distance triangle inequality. Thus deleted coverage lies in T(j+1) minus F. Additive cardinal bounds imply inserted coverage is strictly larger than deleted coverage. Inserted and retained coverage are disjoint because R ≥ 0. The new packing therefore has strictly larger covered cardinality, contradicting maximality.")),
            Paragraph(Text("The argument keeps k=0, R=0, S=0, empty carriers, empty Y and empty families. It requires no countability, bounded geometry, completeness, coloring, Property A or measure packaging. Uniformity in Z is essential to apply sparsification to the selected inner neighborhood.")))),
        Describe.Lean(DescribeId.Create("exists-expanding-maximizer"),
            DeclarationHandle.Create("D5/S3/Geometry/MetricSparsification/PackingExpansion.exists_expanding_maximizer"),
            H("Existence with simultaneous expansion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Choose a finite coverage maximum and apply the every-maximum theorem to all uncovered F. Lemma 2.5 in the source consumes this expansion through finite Hall matching after constructing a partition boundary contained in the uncovered set. Infinite matching, Property A/MSP equivalence, colored rerouting and nuclear dimension are outside this result."))))
        )));
    private static Formula I(string name) => Fm.Id(name);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => Seq(Open, a, Close, Sp, Land, Sp, Open, b, Close);
    private static Formula Imp(Formula a, Formula b) => Seq(Open, a, Close, Sp, Fm.Implies, Sp, Open, b, Close);
    private static Formula ExpansionStatement()
    {
        var x = I("X"); var r = I("R"); var s = I("S"); var k = I("k");
        var y = I("Y"); var u = I("U"); var f = I("F"); var z = I("Z"); var v = I("V");
        var points = Call("Finset", x); var blocks = Call("Finset", points);
        Formula Card(Formula a) => Call("card", a);
        Formula Cov(Formula a) => Call("cov", a);
        var fourK = Multiply(Num(4), k);
        var sparse = All("Z", points, Ex("V", blocks,
            And(Call("Packing", r, s, z, v),
                Le(Multiply(fourK, Card(z)), Add(Multiply(fourK, Card(Cov(v))), Card(z))))));
        var radius = Multiply(fourK, Seq(Open, Add(r, s), Close));
        var conclusion = All("Y", points, All("U", blocks,
            Imp(Call("Max", r, s, y, u), All("F", points,
                Imp(Call("Subset", f, Call("sdiff", y, Cov(u))),
                    Le(Multiply(k, Card(f)), Card(Call("N", y, radius, f))))))));
        return All("R", I("Real"), All("S", I("Real"), All("k", I("Nat"),
            Imp(And(Le(Num(0), r), Le(Num(0), s)), Imp(sparse, conclusion)))));
    }

}
