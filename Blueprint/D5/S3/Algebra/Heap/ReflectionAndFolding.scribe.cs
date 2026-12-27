using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.Heap;

internal sealed class ReflectionAndFoldingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/Heap/ReflectionAndFolding";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), n = F.Id("n"), x = F.Id("x");
        Formula heap = C("HeapLaws", F.Id("T"));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Repeated reflection in a heap gives the powers of a group element, and folding a chain of comparisons leaves only its two ends.",
            H("Reflections and folds in a heap"),
            Blocks(
                Paragraph(Text("A ternary operation T satisfies the heap laws when T(x, x, z) = z, T(x, z, z) = x and T(T(x, y, z), u, v) = T(x, y, T(z, u, v)). The group anchored at a has the product T(x, a, z) and the unit a, and power(a, b, n) is the n-th power of b in it.")),
                Paragraph(Text("For a sequence of points x and a start c, fold(x, c, 0) = c and fold(x, c, n + 1) = T(x at n + 1, x at n, fold(x, c, n)). In a group, increments(x, n) is the product of the factors x at k + 1 times the inverse of x at k, for k from n − 1 down to 0, with later factors on the left.")),
                Paragraph(Text("Equality in the statements is a relation that comes with the operation and that the laws make a congruence. Ordinary equality is one such relation, and equality of the represented rational point is another.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("reflection-iff-powers", "reflection_iff_powers", "Reflection sequences are power sequences",
                    If(heap, All(Vars(a, b, x), Same(And(Eq(At(x, D(0)), a), Eq(At(x, D(1)), b), All(n, Eq(At(x, Grp(Plus(n, D(2)))), C("T", At(x, Grp(Plus(n, D(1)))), At(x, n), At(x, Grp(Plus(n, D(1)))))))), All(n, Eq(At(x, n), C("power", a, b, n)))))),
                    "Each point is the reflection of the point before the last one in the last one. The two starting points determine the whole sequence.",
                    "This is Omega.Heap.Laws.reflection_iff_pow."),
                Law("chain-fold-eq-ends", "chain_fold_eq_ends", "A fold depends on the two ends of the chain",
                    If(heap, All(Vars(x, c, n), Eq(C("fold", x, c, n), C("T", At(x, n), At(x, D(0)), c)))),
                    "All intermediate points cancel, whatever the length of the chain.",
                    "This is Omega.Heap.Laws.chainFold_eq."),
                Law("chain-fold-eq-last", "chain_fold_eq_last", "A fold that starts at the first point ends at the last",
                    If(heap, All(Vars(x, n), Eq(C("fold", x, At(x, D(0)), n), At(x, n)))),
                    "This is Omega.Heap.Laws.chainFold_eq_last."),
                Law("chain-steps-telescope", "chain_steps_telescope", "The ordered product of increments telescopes",
                    If(C("GroupLaws", F.Id("G")), All(Vars(x, n), Eq(C("increments", x, n), C("mul", At(x, n), C("inv", At(x, D(0))))))),
                    "The group need not be commutative.",
                    "This is Omega.GroupOps.Laws.increments_telescope."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula At(Formula family, Formula index) => new Formula.Subscript(family, index);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
