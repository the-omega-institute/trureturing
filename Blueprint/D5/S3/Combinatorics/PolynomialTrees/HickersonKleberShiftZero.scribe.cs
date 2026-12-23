using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PolynomialTrees;

internal sealed class HickersonKleberShiftZeroDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/PolynomialTrees/HickersonKleberShiftZero";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create(
        "D5/L/Rewriting/hickersonkleber1999subtractingsquares");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single bounded-height test and a finite integer-divisor recurrence characterize universal zero reductions.",
        H("Hickerson–Kleber Open Problem 0"),
        Blocks(
            Node("Tree", "Full binary trees",
                All("C", X("Type"), And(Typed(Call("Tree", X("C")), X("Type")), And(All("a", X("C"), Typed(Call("leaf", X("a")), Call("Tree", X("C")))), All("l", Call("Tree", X("C")), All("r", Call("Tree", X("C")), Typed(Call("fork", X("l"), X("r")), Call("Tree", X("C")))))))),
                "The inductive grammar has exactly two constructors, a leaf labeled by an element of C and a fork with two ordered children.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("leaves", "Leaf occurrences",
                All("C", X("Type"), And(All("a", X("C"), Eq(Call("leaves", Call("leaf", X("a"))), Call("singleton", X("a")))), All("l", Call("Tree", X("C")), All("r", Call("Tree", X("C")), Eq(Call("leaves", Call("fork", X("l"), X("r"))), Add(Call("leaves", X("l")), Call("leaves", X("r")))))))),
                "The output is a multiset. Addition counts both occurrences of a repeated label.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("height", "Tree height",
                All("C", X("Type"), And(All("a", X("C"), Eq(Call("height", Call("leaf", X("a"))), D(0))), All("l", Call("Tree", X("C")), All("r", Call("Tree", X("C")), Eq(Call("height", Call("fork", X("l"), X("r"))), Add(Call("max", Call("height", X("l")), Call("height", X("r"))), D(1))))))),
                "The height counts edges in a longest path from the root to a leaf.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("value", "Signed integer translations and tree evaluation",
                All("T", Integers(), And(All("a", Integers(), Eq(Call("value", X("T"), Call("leaf", X("a"))), Add(X("T"), X("a")))), All("l", Call("Tree", Integers()), All("r", Call("Tree", Integers()), Eq(Call("value", X("T"), Call("fork", X("l"), X("r"))), Call("abs", Sub(Pow(Call("value", X("T"), X("l")), D(2)), Pow(Call("value", X("T"), X("r")), D(2))))))))),
                "Leaves have their signed translated value. At a fork take the absolute difference of the squares of the child values.", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("Step", "One reduction move",
                All("A", Call("Multiset", Integers()), All("B", Call("Multiset", Integers()), Iff(Call("Step", X("A"), X("B")), ExistsOver("a", Integers(), ExistsOver("b", Integers(), ExistsOver("C", Call("Multiset", Integers()), And(Eq(X("A"), Call("cons", X("a"), Call("cons", X("b"), X("C")))), Eq(X("B"), Call("cons", Call("abs", Sub(Pow(X("a"), D(2)), Pow(X("b"), D(2)))), X("C")))))))))),
                "Two actual occurrences are removed and their result is inserted, including when the values of the occurrences coincide.", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("Reduces", "Finite reduction sequence",
                All("A", Call("Multiset", Integers()), All("B", Call("Multiset", Integers()), Iff(Call("Reduces", X("A"), X("B")), Call("ReflTransGen", X("Step"), X("A"), X("B"))))),
                "Relation.ReflTransGen denotes reflexive transitive closure. A singleton retains its signed entry.", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("cutoff", "The explicit cutoff",
                All("R", Integers(), All("H", Naturals(), Eq(Call("cutoff", X("R"), X("H")), Add(D(1), Pow(Mul(D(2), X("R")), Pow(D(2), Sub(X("H"), D(1)))))))),
                "The height parameter and exponent subtractions use natural arithmetic.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("valueBound", "A bound on reachable integers",
                All("T", Integers(), All("D", Integers(), All("j", Naturals(), Eq(Call("valueBound", X("T"), X("D"), X("j")), Pow(Add(X("T"), X("D")), Pow(D(2), X("j"))))))),
                "The value bound grows by squaring at each level.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("Table", "Capacity-constrained integer recurrence",
                All("A", Call("Multiset", Integers()), All("T", Integers(), All("D", Integers(), All("q", Integers(), All("m", Call("Multiset", Integers()), And(Iff(Call("Table", X("A"), X("T"), X("D"), D(0), X("q"), X("m")), And(Le(X("m"), X("A")), And(Le(D(0), X("q")), And(Le(X("q"), Call("valueBound", X("T"), X("D"), D(0))), ExistsOver("b", Integers(), And(Eq(X("m"), Call("singleton", X("b"))), Eq(X("q"), Add(X("T"), X("b"))))))))), All("j", Naturals(), Iff(Call("Table", X("A"), X("T"), X("D"), Add(X("j"), D(1)), X("q"), X("m")), And(Le(X("m"), X("A")), And(Le(D(0), X("q")), And(Le(X("q"), Call("valueBound", X("T"), X("D"), Add(X("j"), D(1)))), Or(Call("Table", X("A"), X("T"), X("D"), X("j"), X("q"), X("m")), Or(And(Eq(X("q"), D(0)), ExistsOver("u", Integers(), And(Le(D(0), X("u")), And(Le(X("u"), Call("valueBound", X("T"), X("D"), X("j"))), ExistsOver("M", Call("Multiset", Integers()), ExistsOver("K", Call("Multiset", Integers()), And(Eq(Add(X("M"), X("K")), X("m")), And(Call("Table", X("A"), X("T"), X("D"), X("j"), X("u"), X("M")), Call("Table", X("A"), X("T"), X("D"), X("j"), X("u"), X("K")))))))))), And(Lt(D(0), X("q")), ExistsOver("d", Integers(), ExistsOver("e", Integers(), And(Le(D(1), X("d")), And(Le(X("d"), X("e")), And(Le(X("e"), X("q")), And(Eq(Mul(X("d"), X("e")), X("q")), And(Eq(Call("mod", X("d"), D(2)), Call("mod", X("e"), D(2))), ExistsOver("M", Call("Multiset", Integers()), ExistsOver("K", Call("Multiset", Integers()), And(Eq(Add(X("M"), X("K")), X("m")), And(Call("Table", X("A"), X("T"), X("D"), X("j"), Call("div", Add(X("e"), X("d")), D(2)), X("M")), Call("Table", X("A"), X("T"), X("D"), X("j"), Call("div", Sub(X("e"), X("d")), D(2)), X("K"))))))))))))))))))))))))))),
                "Multiset order is submultiset inclusion. The zero rule combines two equal attainable values. Positive values use divisor pairs of the same parity; both child occurrences count against capacity. The division and remainder are integer operations.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("minOffset", "Minimum input offset",
                All("A", Call("Multiset", Integers()), Implies(Not(Eq(X("A"), D(0))), Eq(Call("minOffset", X("A")), Call("min", Call("toFinset", X("A")))))),
                "The nonempty hypothesis supplies the proof argument to the actual finite-set minimum.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("diameter", "Diameter of the input",
                All("A", Call("Multiset", Integers()), Implies(Not(Eq(X("A"), D(0))), Eq(Call("diameter", X("A")), Sub(Call("max", Call("toFinset", X("A"))), Call("minOffset", X("A")))))),
                "The maximum and minimum are taken over the support of A.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("normalize", "Normalized multiset",
                All("A", Call("Multiset", Integers()), Implies(Not(Eq(X("A"), D(0))), Eq(Call("normalize", X("A")), Call("translate", X("A"), Sub(D(0), Call("minOffset", X("A"))))))),
                "Translate adds its second argument to every occurrence of its first argument, preserving multiplicities.", DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("AuthorUniversal", "The universally zero minimum",
                All("A", Call("Multiset", Integers()), Iff(Call("AuthorUniversal", X("A")), All("n", Integers(), Call("IsLeast", Call("attainable", Call("translate", X("A"), X("n"))), D(0))))),
                "Here attainable(M) is exactly the set of signed integers q for which Reduces(M,{q}) holds. IsLeast asserts membership and comparison with every member. The quantifier includes every signed integer n.", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("result", "A one-translate criterion and an arithmetic criterion",
                All("A", Call("Multiset", Integers()), Implies(Not(Eq(X("A"), D(0))), And(Iff(Call("AuthorUniversal", X("A")), And(Call("Even", Call("card", X("A"))), ExistsOver("t", Call("Tree", Integers()), And(Eq(Call("leaves", X("t")), Call("normalize", X("A"))), And(Le(Call("height", X("t")), Call("div", Call("card", X("A")), D(2))), Eq(Call("value", Call("cutoff", Add(Call("diameter", X("A")), D(1)), Call("div", Call("card", X("A")), D(2))), X("t")), D(0))))))), Iff(Call("AuthorUniversal", X("A")), And(Call("Even", Call("card", X("A"))), Call("Table", Call("normalize", X("A")), Call("cutoff", Add(Call("diameter", X("A")), D(1)), Call("div", Call("card", X("A")), D(2))), Call("diameter", X("A")), Call("div", Call("card", X("A")), D(2)), D(0), Call("normalize", X("A")))))))),
                "Open Problem 0 in Section 4 asks for necessary and sufficient conditions on an arbitrary integer multiset. For a nonempty multiset of size k, write B for its normalization, D for its diameter, H for floor(k/2), and T for 1+(2(D+1)) raised to 2^(H-1). The tested shift of the original input is T minus its minimum. The original authors supply the finite-family polynomial argument. Modulo two the coefficient at exponent 2^i counts leaves at depth i, so a polynomial identity has even leaf counts at every level and height at most H. Nonnegative polynomial majorants bound the coefficients of either signed child comparison below T. Successive removal of constant coefficients then shows that a comparison vanishing at T is identically zero. The divisor recurrence follows by induction on the height allowance, orienting nonnegative child values and factoring their difference of squares. The two equivalences give a finite arithmetic criterion at every cardinality.", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hickerson-kleber-1999-open-problem-0"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        DescribeRole role, AssessedProvenance provenance,
        OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
        DescribeId.Create(name.ToLowerInvariant()), DeclarationHandle.Create(Module + "." + name), H(title),
        StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(Paragraph(Text(prose))), role,
        openProblemResolutionClaim: resolution);

    private static Formula X(string name) => F.Id(name);
    private static Formula Naturals() => Seq(Mathbb, Grp(X("N")));
    private static Formula Integers() => Seq(Mathbb, Grp(X("Z")));
    private static Formula Q(params string[] parts)
    {
        var items = new System.Collections.Generic.List<Formula>();
        foreach (string part in parts)
        {
            if (items.Count > 0) items.Add(Dot);
            items.Add(X(part));
        }
        return Seq(Operatorname, Grp(Seq([.. items])));
    }
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(Q(name), args);
    private static Formula Parenthesized(Formula x) => Seq(Open, x, Close);
    private static Formula Typed(Formula x, Formula type) => Parenthesized(Seq(x, Colon, Sp, type));
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Typed(X(name), type), Comma, Sp, Parenthesized(body));
    private static Formula ExistsOver(string name, Formula type, Formula body) =>
        Seq(Exists, Sp, Typed(X(name), type), Comma, Sp, Parenthesized(body));
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Pow(Formula a, Formula b) => new Formula.Power(a, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Parenthesized(a), FormulaLogicOperator.And, Parenthesized(b));
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Implies, Parenthesized(b));
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Iff, Parenthesized(b));
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Not(Formula a) => new Formula.Not(Parenthesized(a));
    private static Formula Or(Formula a, Formula b) => new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Or, Parenthesized(b));
}
