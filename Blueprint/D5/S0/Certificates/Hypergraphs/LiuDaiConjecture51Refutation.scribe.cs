using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Hypergraphs;

internal sealed class LiuDaiConjecture51RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/liudai2026turanexponents");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "No single forbidden finite triple system has Turán growth of order n to the three halves.",
        H("The three-uniform endpoint of Liu–Dai Conjecture 5.1"),
        Blocks(
            Definition("uniform-edges", "Uniform", "Uniform hypergraph",
                UniformFormula(),
                "Every edge is a finite set of the specified cardinality. The ambient vertex carrier includes isolates."),
            Definition("full-copy", "Copy", "Copy of the forbidden hypergraph",
                CopyFormula(),
                "A copy is an embedding of vertex types that sends the image of each source edge to a host edge. The host may have extra edges."),
            Definition("extremal-count", "extremal", "Turán number",
                ExtremalFormula(),
                "The finite supremum takes value zero on an empty family. Each host has exactly n vertices and has edges of cardinality k."),
            Definition("eventual-bounds", "ThetaAt", "Eventual two-sided bounds",
                ThetaFormula(),
                "The exponent is calculated in the rationals and cast to the reals. Real powers are taken at the natural vertex counts."),
            Definition("rational-turan-exponent-claim", "claim", "Liu–Dai Conjecture 5.1",
                ClaimFormula(),
                "The rational interval includes both endpoints. The existential quantifiers specify a single finite k-uniform hypergraph, whose entire vertex set is relabelled as Fin m."),
            Describe.Lean(DescribeId.Create("rational-turan-exponent-refutation"),
                DeclarationHandle.Create(Prefix + "result"), H("Refutation at the three-uniform endpoint"),
                StatementSource.FromAuthor(F.Disp(new Formula.Not(ClaimBody()))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take k = 3 and r = 3/2. For an edgeless forbidden hypergraph every sufficiently large host contains a copy, and the empty maximum is zero. "
                        + "For a single forbidden edge the extremal count is zero once a copy of the edge can be extended over the isolated vertices.")),
                    Paragraph(Text(
                        "For a nonempty forbidden hypergraph with no common vertex, take triples through a fixed vertex with one vertex in each of two other parts of size q. "
                        + "If two distinct forbidden edges share a pair, take the tripartite cyclic construction with coordinates i, j, and i + j modulo q. "
                        + "A pair determines its possible edge uniquely. Each host has q squared edges on 3q vertices, which violates an eventual upper bound of order three halves.")),
                    Paragraph(Text(
                        "In the remaining case every forbidden edge contains a common vertex, and the pairs left after removing it are disjoint. "
                        + "A matching of the required size in a host link would give a copy after extending the injection over the isolates. "
                        + "The endpoints of a largest matching cover each link. Direct arcs within each host triple towards the corresponding covers. "
                        + "A directed path through the three distinct vertices recovers that triple. "
                        + "For t forbidden edges the number of paths is at most n times the square of twice t minus two, violating an eventual positive lower bound of order three halves.")),
                    Paragraph(Text(
                        "The linear order of the singleton-core sunflower bound is classical, as shown by Duke–Erdős and Chung–Frankl. "
                        + "Brown–Erdős–Sós established the quadratic order for forbidding two triples sharing a pair. Liu–Dai also give the corresponding lower bound in Lemma 4.1. "
                        + "Bradač–Bucić–Sudakov bound the singleton-core sunflower by counting bounded extensions from link covers. "
                        + "Cheng–Gerbner–Hama Karim–Zhou state the eventual linear bound for the suspension of a matching."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("liu-dai-2026-rational-turan-exponents"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock.Describe Definition(string id, string name, string title, Formula statement, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(F.Disp(statement)), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula UniformFormula()
    {
        Formula v = Id("V"), k = Id("k"), edges = Id("E"), e = Id("e");
        return All("V", Id("Type"), All("k", Id("Nat"), All("E", Family(v),
            Iff(Call("Uniform", k, edges), All("e", Call("Finset", v),
                Implies(Member(e, edges), Equal(Call("card", e), k)))))));
    }

    private static Formula CopyFormula()
    {
        Formula v = Id("V"), w = Id("W"), source = Id("F"), host = Id("H"), e = Id("e"), f = Id("f");
        return All("V", Id("Type"), All("W", Id("Type"), F.Seq(
            F.OpenBracket, Call("DecidableEq", w), F.CloseBracket, F.Sp,
            All("F", Family(v), All("H", Family(w),
                Iff(Call("Copy", source, host), Exists("f", Call("Embedding", v, w),
                    All("e", Call("Finset", v), Implies(Member(e, source),
                        Member(Call("image", f, e), host))))))))));
    }

    private static Formula ExtremalFormula()
    {
        Formula m = Id("m"), n = Id("n"), k = Id("k"), source = Id("F"), host = Id("H");
        Formula free = And(Call("Uniform", k, host), new Formula.Not(Call("Copy", source, host)));
        Formula counts = new Formula.SetBuilder(Call("card", host), host,
            F.Seq(Family(Call("Fin", n)), F.Comma, F.Sp, free));
        return All("m", Id("Nat"), All("k", Id("Nat"), All("n", Id("Nat"),
            All("F", Family(Call("Fin", m)), Equal(Call("extremal", k, n, source), Call("sup", counts))))));
    }

    private static Formula ThetaFormula()
    {
        Formula m = Id("m"), n = Id("n"), k = Id("k"), r = Id("r"), source = Id("F");
        Formula c = Id("c"), upper = Id("C"), threshold = Id("N");
        Formula power = new Formula.Power(Call("castReal", n),
            Call("castReal", Subtract(Call("castRational", k), r)));
        Formula count = Call("castReal", Call("extremal", k, n, source));
        Formula bounds = And(Le(Multiply(c, power), count), Le(count, Multiply(upper, power)));
        Formula lhs = Call("ThetaAt", k, r, source);
        Formula rhs = Exists("c", Id("Real"), Exists("C", Id("Real"),
            And(Lt(Num(0), c), And(Lt(Num(0), upper),
                Exists("N", Id("Nat"), All("n", Id("Nat"), Implies(Le(threshold, n), bounds)))))));
        return All("m", Id("Nat"), All("k", Id("Nat"), All("r", Id("Rat"),
            All("F", Family(Call("Fin", m)), Iff(lhs, rhs)))));
    }

    private static Formula ClaimFormula() => Iff(Id("claim"), ClaimBody());

    private static Formula ClaimBody()
    {
        Formula k = Id("k"), r = Id("r"), m = Id("m"), source = Id("F");
        Formula witness = Exists("m", Id("Nat"), Exists("F", Family(Call("Fin", m)),
            And(Call("Uniform", k, source), Call("ThetaAt", k, r, source))));
        return All("k", Id("Nat"), Implies(Le(Num(3), k),
            All("r", Id("Rat"), Implies(Le(Num(1), r),
                Implies(Le(r, new Formula.Fraction(Call("castRational", k), Num(2))), witness)))));
    }

    private static Formula Family(Formula v) => Call("Finset", Call("Finset", v));
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Exists(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Member(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
}
