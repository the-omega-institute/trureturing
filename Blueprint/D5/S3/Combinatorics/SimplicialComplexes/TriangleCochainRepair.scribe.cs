using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SimplicialComplexes;

internal sealed class TriangleCochainRepairDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/SimplicialComplexes/TriangleCochainRepair";

    public DocumentDefinition Create()
    {
        Formula v = F.Id("V"), e = F.Id("e"), f = F.Id("F"), r = F.Id("r"), i = F.Id("i"), j = F.Id("j"), k = F.Id("k");
        Formula defects = C("defects", f), size = C("size", v), read = C("errors", f, C("at", r, f));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Counting the ordered tetrahedra on which the coboundary of a function on ordered triangles is nonzero, and repairing the function by a function on edges.",
            H("Repairing a function on triangles by a function on edges"),
            Blocks(
                Paragraph(Text("The letter V stands for a set of vertices, A for a commutative group, e for functions from ordered pairs of vertices to A, and F for functions from ordered triples of vertices to A. The entries of pairs, triples and quadruples may repeat. The coboundary d e is a function on ordered triples and d F a function on ordered quadruples. They are given by the first theorem.")),
                Paragraph(Text("The function at(r, F) has the value F(r, i, j) at (i, j). The number errors(F, e) counts the triples at which F differs from d e, and defects(F) counts the quadruples at which d F is not 0. The Lean statement takes these numbers as hypotheses of the form that exactly n triples or quadruples have a property. The last theorem says that the numbers exist.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("alternating-signs", "alternating_signs", "The two coboundaries with alternating signs",
                    And(All(Vars(e, i, j, k), Eq(At(Paren(Seq(F.Id("d"), Sp, e)), i, j, k),
                            Plus(Less(C("e", j, k), C("e", i, k)), C("e", i, j)))),
                        All(Vars(f, r, i, j, k), Eq(At(Paren(Seq(F.Id("d"), Sp, f)), r, i, j, k),
                            Less(Plus(Less(C("F", i, j, k), C("F", r, j, k)), C("F", r, i, k)), C("F", r, i, j))))),
                    "The vertices may be infinite in number. The library defines the coboundaries with the terms in another order.",
                    "The clauses are Omega.SimplicialCoboundary.d1_eq_alternating and d2_eq_alternating."),
                Law("defect-count-repair", "defect_count_and_repair", "Defects count the errors of all repairs read off at a vertex",
                    If(And(C("finite", v), Lt(D(0), size)), All(f, And(
                        Eq(Seq(new Formula.Subscript(Sum, r), Sp, read), defects),
                        Some(r, Le(Times(size, read), defects)),
                        All(e, Le(defects, Times(D(4), size, C("errors", f, e)))),
                        Same(Eq(Paren(Seq(F.Id("d"), Sp, f)), D(0)), Some(e, Eq(f, Paren(Seq(F.Id("d"), Sp, e)))))))),
                    "The sum runs over all vertices. The second clause follows from it, because some vertex has at most the average number of errors. The third clause says that no function on edges repairs F with fewer than defects(F) / (4 size(V)) errors.",
                    "The last clause also holds for an infinite set with a chosen vertex. That case is the theorem d2_eq_zero_iff in the module on simplicial exactness.",
                    "This is Omega.SimplicialCoboundary.tetra_defects_incidence_repair_and_exactness."),
                Law("counts-exist", "counts_exist", "The numbers of errors and defects exist",
                    If(And(C("finite", v), C("zeroTest", F.Id("A"))), All(f, And(
                        All(r, C("isNumber", read)), All(e, C("isNumber", C("errors", f, e))), C("isNumber", defects)))),
                    "Here finite(V) includes a Boolean equality test for the vertices, zeroTest(A) says that every element of A is 0 or not 0, and isNumber says that exactly n triples or quadruples are counted for some n. The set of vertices may be empty.",
                    "This is Omega.SimplicialCoboundary.exists_repair_counts."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula At(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Lt(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThan, right);
    private static Formula Le(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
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
