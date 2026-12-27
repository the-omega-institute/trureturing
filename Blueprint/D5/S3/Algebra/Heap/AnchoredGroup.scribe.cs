using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.Heap;

internal sealed class AnchoredGroupDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/Heap/AnchoredGroup";

    public DocumentDefinition Create()
    {
        Formula o = F.Id("o"), p = F.Id("p"), q = F.Id("q"), x = F.Id("x"), y = F.Id("y"), z = F.Id("z"), g = F.Id("G");
        Formula heap = C("HeapLaws", F.Id("T"));
        return DocumentDefinition.Create(ScribeNode.Create(
            "The laws of a ternary comparison operation are those of x y⁻¹ z in a group with a chosen unit, and changing the unit is an isomorphism.",
            H("Heaps and their anchored groups"),
            Blocks(
                Paragraph(Text("A ternary operation T on a set satisfies the heap laws when T(x, x, z) = z, T(x, z, z) = x and T(T(x, y, z), u, v) = T(x, y, T(z, u, v)). For a base point o the group anchored at o has the product T(x, o, z), the unit o and the inverse T(o, x, o). It is written group(o), with product mul and inverse inv.")),
                Paragraph(Text("Equality in the statements is a relation that comes with the operation and that the laws make a congruence. Ordinary equality is one such relation, and equality of the represented rational point is another. The heap laws and the group laws include that the relation is a congruence for the operations.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("heap-laws-iff-group", "heap_laws_iff_group", "A heap is a group without its unit",
                    All(o, Same(heap, Some(g, And(C("GroupLaws", g), Eq(C("one", g), o), All(Vars(x, y, z), Eq(C("T", x, y, z), C("heap", g, x, y, z))))))),
                    "Here heap(G, x, y, z) is the element x y⁻¹ z of the group G. The base point o is arbitrary, so any element can serve as the unit.",
                    "This is Omega.Heap.laws_iff_group."),
                Law("anchored-group-laws", "anchored_group_laws", "The group at a base point",
                    If(heap, All(o, And(C("GroupLaws", C("group", o)), All(Vars(x, y, z), Eq(C("T", x, y, z), C("mul", C("mul", x, C("inv", y)), z)))))),
                    "The product and the inverse on the right are those of the group anchored at o. The left side does not mention o.",
                    "This is Omega.Heap.Laws.groupAt_laws together with Omega.Heap.Laws.tri_eq_mul_inv_mul."),
                Law("right-change-isomorphism", "right_change_isomorphism", "Changing the base point on the right",
                    If(heap, All(Vars(o, p), And(C("mutuallyInverseIsomorphisms", C("right", o, p), C("right", p, o)), All(Vars(q, x), Eq(C("T", C("T", x, o, p), p, q), C("T", x, o, q)))))),
                    "The map right(o, p) sends x to T(x, o, p). It is an isomorphism from the group at o to the group at p, and right(p, o) is its inverse. The second part says that two changes of base point compose to one.",
                    "This is Omega.Heap.Laws.baseChange_isIso together with Omega.Heap.Laws.baseChange_comp."),
                Law("left-change-isomorphism", "left_change_isomorphism", "Changing the base point on the left",
                    If(heap, All(Vars(o, p), And(C("mutuallyInverseIsomorphisms", C("left", o, p), C("left", p, o)), All(Vars(q, x), Eq(C("T", q, p, C("T", p, o, x)), C("T", q, o, x)))))),
                    "The map left(o, p) sends x to T(p, o, x). With q = o the second part says that going from o to p and back changes nothing.",
                    "This is Omega.Heap.Laws.leftBaseChange_isIso together with Omega.Heap.Laws.leftBaseChange_comp."),
                Law("outer-order-matters-iff", "outer_order_matters_iff", "When the outer entries can be exchanged",
                    If(heap, All(o, Same(Some(Vars(x, y, z), Ne(C("T", x, y, z), C("T", z, y, x))), Some(Vars(x, z), Ne(C("T", x, o, z), C("T", z, o, x)))))),
                    "The right side says that the group anchored at o is not commutative. The answer is therefore the same at every base point.",
                    "This is Omega.Heap.Laws.noncommutative_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
