using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.ShlykCleanReduction;

internal sealed class OneStepReductionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/shlyk2026partitionconvexity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "There exists a type-t21 partition simplex with a unique interior lattice point and no clean one-step boundary replacement.",
        H("A counterexample to universal one-step clean reduction for type t21"),
        Blocks(
            Paragraph(Text("In §3.4 of On the Vertex Growth Rate of Integer Partition Polytopes and Their Non-Vertex Structure (arXiv:2611.24835v1), Vladimir A. Shlyk calls a simplex clean when its lattice points are the vertices and the represented partition, which is strictly interior. He reports reductions for types t10, t12 and t15 by replacing one vertex with an extra boundary lattice point. For type t21 he writes, “For type t21, this reduction property remains unproven.” The paragraph describes a boundary point at the barycenter of a 3-face for t21 and leaves the input quantifiers, boundary-point count and interior uniqueness implicit.")),
            Paragraph(Text("The original carrier consists of multiplicity vectors indexed by all positive part sizes through n. Index s in Fin n corresponds to size s.val + 1. Each coordinate is a nonnegative integer and the weighted sum is n. Coordinatewise real casts embed these vectors in the ambient real space. Every lattice point in a simplex of such partitions satisfies the same weighted sum and coordinatewise nonnegativity, hence is a partition of n.")),
            View(Partition()),
            View(Combination()),
            Paragraph(Text("A representation combines distinct other partitions of the same total with strictly positive real weights. Repeated summands can be combined into one by adding weights. Exact index five means that five summands suffice and that every such representation, of any finite size, has at least five summands.")),
            View(Representation()),
            View(Index()),
            Paragraph(Text("InSimplex uses nonnegative weights, and InSimplexInterior uses strictly positive weights. For an affinely independent family this interior is relative to the affine hull. ExtraBoundaryPoint requires a same-total partition in the simplex outside its relative interior and different from each vertex.")),
            View(SimplexMembership("InSimplex", FormulaRelationOperator.LessThanOrEqual)),
            View(SimplexMembership("InSimplexInterior", FormulaRelationOperator.LessThan)),
            View(Boundary()),
            View(CleanSimplex()),
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("The universal one-step assertion"), StatementSource.FromAuthor(Disp(Claim())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    View(Coefficients()),
                    Paragraph(Text("This is the explicitly quantified universal coefficient-type interpretation of §3.4. The quantifiers range over every positive total, every partition of exact index five and every ordered affinely independent five-vertex representation with the displayed weights up to permutation. The center must be the unique interior lattice point of the original simplex, and the input may have multiple extra boundary points. The conclusion asks for one extra boundary point and one vertex to replace, with the other four vertices fixed."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("The universal one-step assertion is false"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At total 45177903802221246, the eight chosen part sizes encode columns of a four-row system in base 2143. The sum of the four rows occupies the leading digit. This bounds each nonnegative row value below the base, so the partition equation recovers all four rows without carries. The first row bounds the fifth multiplicity by 21. The other rows give congruences for the first three multiplicities, and the finite residue check gives exactly eleven supported vectors.")),
                    Paragraph(Text("Zero-extend these multiplicity vectors at their corresponding part sizes. Reading the first four multiplicities and tripling the fifth maps the first five vectors to 63 times the five coordinate vectors and maps the center to (21, 15, 12, 12, 3). The remaining three multiplicities are determined affinely by the row equations. The projection proves affine independence and transfers convex combinations in both directions.")),
                    Paragraph(Text("Positivity confines any representation of the center to the eight allowed sizes. The first two numerator coordinates force the first two vertices, and no pair of remaining points can supply the last three coordinates. The five-vertex representation attains this lower bound. The supported fiber also exhausts the original simplex's lattice points. Only the center has all five numerator coordinates positive, and the five labels between the vertices and the center are extra boundary points.")),
                    Paragraph(Text("There are 25 updates, one for each pair of extra boundary point and deleted vertex. At the deleted coordinate, the inserted point must supply the center's entire numerator. The other weights follow by subtraction, and their nonnegativity gives cross-product inequalities. Only five pairs pass this test. For each of these pairs, the same inequalities certify an additional lattice point distinct from the center and all five new vertices. The affine reconstruction makes that point a partition in the original carrier.")),
                    Paragraph(Text("With exactly one extra boundary point and a unique interior lattice point, the forced facet point gives a clean type-t6 replacement by the barycentric argument in the problem note. The reconstructed type-t21 simplex for Shlyk's displayed partition of 100 has those two uniqueness properties. Its extra point has facet weights (3, 1, 1, 2)/7. A literal arithmetic centroid would have four coefficients of 1/4 and would force a second interior lattice point in a type-t21 simplex.")),
                    Paragraph(Text("Shlyk's earlier Theorem 3 (arXiv:1805.07989v2) supplies the descent to a clean simplex. Whether every eligible center has some type-t21 starting simplex admitting a clean one-step replacement remains unsettled here."))),
                DescribeRole.Theorem)
        )));

    private static Formula Partition()
    {
        var n = F.Id("n"); var p = F.Id("p"); var s = F.Id("s");
        var size = Seq(Open, Add(Call("val", s), Num(1)), Close);
        return All("n", Natural(), All("p", Carrier(n),
            IffBetween(Call("IsPartition", p), Equal(SumOver("s", Fin(n), Multiply(size, Call("p", s))), n))));
    }

    private static Formula Combination()
    {
        var n = F.Id("n"); var r = F.Id("r"); var p = F.Id("p"); var v = F.Id("v"); var w = F.Id("w");
        var i = F.Id("i"); var s = F.Id("s");
        var coordinates = All("s", Fin(n), Equal(Cast(Call("p", s)),
            SumOver("i", Fin(r), Multiply(Call("w", i), Cast(Call("v", i, s))))));
        var normalized = Equal(SumOver("i", Fin(r), Call("w", i)), Num(1));
        var body = IffBetween(Call("Combines", p, v, w), And(normalized, coordinates));
        return All("n", Natural(), All("r", Natural(), All("p", Carrier(n),
            All("v", Family(n, r), All("w", Weights(r), body)))));
    }

    private static Formula Index()
    {
        var n = F.Id("n"); var p = F.Id("p"); var v = F.Id("v"); var w = F.Id("w"); var k = F.Id("k");
        var representation = Call("Representation", p, v, w);
        var attained = Some("v", Family(n, Num(5)), Some("w", Weights(Num(5)), representation));
        var lowerBound = All("k", Natural(), All("v", Family(n, k), All("w", Weights(k),
            ImpliesWhen(representation, new Formula.Relation(Num(5), FormulaRelationOperator.LessThanOrEqual, k)))));
        return All("n", Natural(), All("p", Carrier(n),
            IffBetween(Call("ExactIndex", p, Num(5)), And(attained, lowerBound))));
    }

    private static Formula Representation()
    {
        var n = F.Id("n"); var r = F.Id("r"); var p = F.Id("p"); var v = F.Id("v"); var w = F.Id("w");
        var i = F.Id("i");
        var summands = All("i", Fin(r), And(Call("IsPartition", Call("v", i)),
            And(NotEqual(Call("v", i), p), new Formula.Relation(Num(0), FormulaRelationOperator.LessThan, Call("w", i)))));
        var conditions = And(Call("Injective", v), And(summands, Call("Combines", p, v, w)));
        var body = IffBetween(Call("Representation", p, v, w), conditions);
        return All("n", Natural(), All("r", Natural(), All("p", Carrier(n),
            All("v", Family(n, r), All("w", Weights(r), body)))));
    }

    private static Formula SimplexMembership(string predicate, FormulaRelationOperator sign)
    {
        var n = F.Id("n"); var q = F.Id("q"); var v = F.Id("v"); var w = F.Id("w");
        var five = Num(5);
        var weights = All("i", Fin(five), new Formula.Relation(Num(0), sign, Call("w", F.Id("i"))));
        var exists = Some("w", Weights(five), And(weights, Call("Combines", q, v, w)));
        return All("n", Natural(), All("v", Family(n, five), All("q", Carrier(n),
            IffBetween(Call(predicate, v, q), exists))));
    }

    private static Formula Boundary()
    {
        var n = F.Id("n"); var v = F.Id("v"); var q = F.Id("q");
        var conditions = And(Call("IsPartition", q), And(Call("InSimplex", v, q),
            And(new Formula.Not(Call("InSimplexInterior", v, q)), new Formula.Not(Member(q, Call("range", v))))));
        return All("n", Natural(), All("v", Family(n, Num(5)), All("q", Carrier(n),
            IffBetween(Call("ExtraBoundaryPoint", v, q), conditions))));
    }

    private static Formula CleanSimplex()
    {
        var n = F.Id("n"); var p = F.Id("p"); var v = F.Id("v"); var q = F.Id("q");
        var exhausted = All("q", Carrier(n), ImpliesWhen(Call("IsPartition", q),
            ImpliesWhen(Call("InSimplex", v, q), Or(Equal(q, p), Member(q, Call("range", v))))));
        var conditions = And(AffineIndependent(v), And(Call("InSimplexInterior", v, p), exhausted));
        return All("n", Natural(), All("v", Family(n, Num(5)), All("p", Carrier(n),
            IffBetween(Call("Clean", v, p), conditions))));
    }

    private static Formula Claim()
    {
        var n = F.Id("n"); var p = F.Id("p"); var v = F.Id("v"); var q = F.Id("q"); var j = F.Id("j");
        var hasType = Some("sigma", Call("Perm", Fin(Num(5))), Call("Representation", p, v,
            Seq(TypeWeights(), Circ, Sp, F.Id("sigma"))));
        var unique = All("q", Carrier(n), ImpliesWhen(Call("IsPartition", q),
            ImpliesWhen(Call("InSimplexInterior", v, q), Equal(q, p))));
        var conclusion = Some("q", Carrier(n), Some("j", Fin(Num(5)),
            And(Call("ExtraBoundaryPoint", v, q), Call("Clean", Call("update", v, j, q), p))));
        var premises = And(new Formula.Relation(Num(0), FormulaRelationOperator.LessThan, n),
            And(Call("IsPartition", p), And(Call("ExactIndex", p, Num(5)),
                And(AffineIndependent(v), And(hasType, unique)))));
        return Equal(F.Id("claim"), All("n", Natural(), All("p", Carrier(n), All("v", Family(n, Num(5)),
            ImpliesWhen(premises, conclusion)))));
    }

    private static Formula TypeWeights() => new Formula.Subscript(F.Id("t"), Num(21));
    private static Formula Coefficients() => Equal(TypeWeights(), Seq(Open,
        new Formula.Fraction(Num(7), Num(21)), Comma, Sp,
        new Formula.Fraction(Num(5), Num(21)), Comma, Sp,
        new Formula.Fraction(Num(4), Num(21)), Comma, Sp,
        new Formula.Fraction(Num(4), Num(21)), Comma, Sp,
        new Formula.Fraction(Num(1), Num(21)), Close));

    private static DocumentBlock View(Formula formula) => new DocumentBlock.DisplayFormula(Disp(formula));
    private static Formula Natural() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Real() => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Cast(Formula value) => Seq(Open, value, Colon, Sp, Real(), Close);
    private static Formula Fin(Formula size) => Call("Fin", size);
    private static Formula Carrier(Formula n) => new Formula.TypeArrow(Fin(n), Natural());
    private static Formula Family(Formula n, Formula count) => new Formula.TypeArrow(Fin(count), Carrier(n));
    private static Formula Weights(Formula count) => new Formula.TypeArrow(Fin(count), Real());
    private static Formula AffineIndependent(Formula family) =>
        Call("AffineIndependent", Real(), Seq(F.Id("realVector"), Circ, Sp, family));
    private static Formula All(string name, Formula type, Formula body) => Bind(FormulaQuantifier.ForAll, name, type, body);
    private static Formula Some(string name, Formula type, Formula body) => Bind(FormulaQuantifier.Exists, name, type, body);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);
    private static Formula Member(Formula value, Formula set) => new Formula.Relation(value, FormulaRelationOperator.MemberOf, set);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Or(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Or, b);
    private static Formula ImpliesWhen(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula IffBetween(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula SumOver(string index, Formula domain, Formula term) =>
        Seq(new Formula.Subscript(Sum, Member(F.Id(index), domain)), Sp, term);
}
