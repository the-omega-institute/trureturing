using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.OrderedTrees;

internal sealed class BracketingSeparationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/OrderedTrees/BracketingSeparation.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/kataiurbanwaldhauser2022matrices");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Different bracketings of the same factors define different functions as soon as an operation with an identity has one nonassociating triple.",
        H("Bracketings over an operation with an identity"),
        Blocks(
            Paragraph(Text(
                "A bracketing of m factors is a binary tree with m leaves, and the factors are read from left to right. The set G carries a binary "
                + "operation and an element 1 with 1a = a = a1 for all a. Nothing else is assumed.")),
            Paragraph(Text(
                "The results of this page are known. The count is stated by Kátai-Urbán and Waldhauser as Proposition 5.2 of the journal text, "
                + "J. Mult.-Valued Logic Soft Comput. 39 (2022), no. 1, 111–134, Zbl 1568.06006. It is Proposition 2.2 of arXiv:2001.04656v1. "
                + "The uniform positions and the two values in the first theorem are read off from its proof.")),
            Paragraph(Text(
                "The identity must be two-sided. Subtraction of integers has only the right identity 0 and is not associative. The five "
                + "bracketings of a, b, c, d give only four functions, because (a - (b - c)) - d and a - (b - (c - d)) both equal a - b + c - d. "
                + "This example is a hand computation and is not compiled in Lean. For m = 0 there is no bracketing, so the count needs m ≥ 1.")),
            Definition("product-from", "The product along a tree", "productFrom",
                "The entries x(n), x(n+1), ... are multiplied in the order prescribed by the tree. A leaf reads one entry. At an inner node the "
                + "right subtree starts after the entries read by the left subtree."),
            Definition("bracketed-product", "The product of a finite sequence", "bracketedProduct",
                "For a tree T with m leaves and x in G^m this is the product of x(0), ..., x(m-1) bracketed by T. Every leaf reads an entry of x. "
                + "For a tree with more than m leaves the missing entries are taken to be 1, and for a tree with fewer leaves the remaining entries are ignored."),
            Definition("triple-input", "An input with three marked entries", "tripleInput",
                "The input has the entries u, v, w at the positions i, j, k and the entry 1 at every other position."),
            Describe.Lean(
                DescribeId.Create("separating-positions"),
                DeclarationHandle.Create(Prefix + "exists_positions_separating"),
                H("Three positions separate two bracketings"),
                StatementSource.FromAuthor(Disp(Separation())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Here S and T are binary trees, Fin(m) is the set of positions 0, ..., m-1, and G runs over the sets with a binary operation and a "
                        + "two-sided identity. The input x has the entries u, v, w at the positions i, j, k and 1 elsewhere. The positions, and "
                        + "which of the two trees gives (uv)w, depend on S and T alone. If (uv)w and u(vw) differ, the two bracketings give different values at x.")),
                    Paragraph(Text(
                        "Entries equal to 1 disappear from a product. A subtree that reads one marked entry gives this entry, and a subtree that reads two "
                        + "marked entries gives their product in order. The proof is an induction on S.")),
                    Paragraph(Text(
                        "Suppose first that the roots of S and T cut the factors at different places. Mark the first factor, the first factor after the "
                        + "earlier cut and the first factor after the later cut. In the tree with the earlier cut the left part reads u and the right "
                        + "part reads v and w, so its value is u(vw). In the other tree the left part reads u and v, so its value is (uv)w.")),
                    Paragraph(Text(
                        "Suppose now that the roots cut at the same place. Then the left parts differ or the right parts differ. The induction "
                        + "hypothesis marks three positions in a part where the trees differ, and the other part has the value 1 in both trees."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("number-of-bracketing-functions"),
                DeclarationHandle.Create(Prefix + "ncard_bracketedProduct"),
                H("One function or a Catalan number of functions"),
                StatementSource.FromAuthor(Disp(Count())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "The set in the formula consists of the functions from G^m to G that send x to its product along a tree with m leaves. "
                        + "The number C(n) is the nth Catalan number, with C(0) = 1.")),
                    Paragraph(Text(
                        "If the operation is associative, the product along every tree equals the product taken from the right, so there is one function. "
                        + "If some triple does not associate, two different trees with m leaves take different values at the input of the previous theorem. "
                        + "The functions therefore correspond to the trees with m - 1 inner nodes, and their number is C(m-1)."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string id, string title, string declaration, string prose) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            DescribeRole.Definition);

    private static Formula X(string name) => F.Id(name);
    private static Formula Word(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Word(name), [.. args]);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Rel(Formula left, FormulaRelationOperator op, Formula right) =>
        new Formula.Relation(left, op, right);
    private static Formula Equal(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Differ(Formula left, Formula right) => Rel(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(Par(left), FormulaLogicOperator.And, Par(right));
    private static Formula Or(Formula left, Formula right) =>
        new Formula.Logic(Par(left), FormulaLogicOperator.Or, Par(right));
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(Par(left), FormulaLogicOperator.Implies, Par(right));

    private static Formula Naturals => Seq(Mathbb, Grp(X("N")));
    private static Formula LeftProduct =>
        Seq(Par(Seq(X("u"), Sp, Cdot, Sp, X("v"))), Sp, Cdot, Sp, X("w"));
    private static Formula RightProduct =>
        Seq(X("u"), Sp, Cdot, Sp, Par(Seq(X("v"), Sp, Cdot, Sp, X("w"))));
    private static Formula ForTriples(Formula body) =>
        All("u", X("G"), All("v", X("G"), All("w", X("G"), body)));

    private static Formula Separation()
    {
        Formula m = X("m");
        Formula fin = Call("Fin", m);
        Formula tree = Word("Tree");
        Formula input = Call("input", X("i"), X("j"), X("k"), X("u"), X("v"), X("w"));
        Formula Value(string name) => Call("product", X(name), input);
        Formula first = And(Equal(Value("S"), LeftProduct), Equal(Value("T"), RightProduct));
        Formula second = And(Equal(Value("S"), RightProduct), Equal(Value("T"), LeftProduct));
        Formula Uniform(Formula values) => All("G", Word("UnitalMagma"), ForTriples(values));
        Formula sides = Or(Uniform(first), Uniform(second));
        Formula order = And(Rel(X("i"), FormulaRelationOperator.LessThan, X("j")),
            Rel(X("j"), FormulaRelationOperator.LessThan, X("k")));
        Formula conclusion = Some("i", fin, Some("j", fin, Some("k", fin, And(order, sides))));
        Formula hypotheses = And(And(Equal(Call("leaves", X("S")), m), Equal(Call("leaves", X("T")), m)),
            Differ(X("S"), X("T")));
        return All("m", Naturals, All("S", tree, All("T", tree, Implies(hypotheses, conclusion))));
    }

    private static Formula Count()
    {
        Formula m = X("m");
        Formula functions = Call("card", Seq(OpenBrace, Sp, Call("product", X("T")), Sp, Mid, Sp,
            Equal(Call("leaves", X("T")), m), Sp, CloseBrace));
        Formula associative = Implies(ForTriples(Equal(LeftProduct, RightProduct)), Equal(functions, D(1)));
        Formula some = Some("u", X("G"), Some("v", X("G"), Some("w", X("G"), Differ(LeftProduct, RightProduct))));
        Formula nonassociative = Implies(some, Equal(functions, Call("C", Seq(m, Minus, D(1)))));
        return All("G", Word("UnitalMagma"), All("m", Naturals, Implies(
            Rel(D(1), FormulaRelationOperator.LessThanOrEqual, m), And(associative, nonassociative))));
    }
}
