using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class ThreeLetterRegularTracesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/ThreeLetterRegularTraces";

    public DocumentDefinition Create()
    {
        Formula vA = F.Id("A");
        Formula vC = F.Id("C");
        Formula vE = F.Id("E");
        Formula vQ = F.Id("Q");
        Formula vX = F.Id("X");
        Formula vY = F.Id("Y");
        Formula va = F.Id("a");
        Formula vb = F.Id("b");
        Formula vn = F.Id("n");
        Formula vs = F.Id("s");
        Formula vt = F.Id("t");
        Formula vw = F.Id("w");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Traces at three permutations of three letters give the moments of each block up to the factors three and six, while the ordinary traces of all powers do not separate the blocks.",
            H("Traces on the six permutations of three letters"),
            Blocks(
                Paragraph(Text("Let E be the identity matrix of size six, whose rows are indexed by the permutations of three letters. Q is the projection to the part of the space that belongs to the irreducible representation of dimension two, T, U and V are the right translations by the transpositions of the first two, of the last two and of the outer two letters, X = 3 Q (E + T), Y = 6 (E - Q), A = T + 2 U and C = T + U + V. X, Y, A and C are integer matrices.")),
                Paragraph(Text("For the last two theorems let R be a commutative ring. For values a and b on the two one-dimensional parts and a moment w of the block of size two let one(a, b, w) = a + b + 2w, swap(a, b) = a - b and cyc(a, b, w) = a + b - w. These are the traces at the identity, at a transposition and at a three-cycle. The two theorems are identities in R and do not claim that an operator has these traces.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("equal-traces-of-different-blocks", "equal_traces_of_different_blocks", "Equal traces of operators in different blocks",
                    And(All(Vars(va, vb, vn), And(Eq(C("tr", Pow(Plus(Times(va, vE), Times(vb,
                        vX)), vn)), Plus(Times(D(4), Pow(va, vn)), Times(D(2), Pow(Plus(va, Times(D(6),
                        vb)), vn)))), Eq(C("tr", Pow(Plus(Times(va, vE), Times(vb, vY)), vn)),
                        Plus(Times(D(4), Pow(va, vn)), Times(D(2), Pow(Plus(va, Times(D(6), vb)),
                        vn)))))), All(Vars(vs, vt), And(Eq(C("det", Minus(Times(vs, vE), Times(vt,
                        vX))), Times(Pow(vs, D(4)), Pow(Minus(vs, Times(D(6), vt)), D(2)))),
                        Eq(C("det", Minus(Times(vs, vE), Times(vt, vY))), Times(Pow(vs, D(4)),
                        Pow(Minus(vs, Times(D(6), vt)), D(2)))))), Eq(Times(vQ, vX), vX), Eq(Times(vQ,
                        vY), D(0))),
                    "X acts in the part of dimension four and Y in its complement of dimension two, and tr is the trace. The Lean statement uses three times Q in place of Q.",
                    "These are Omega.ThreeLetterTranslations.trace_powers, det_inside_outside and projection_times."),
                Law("transposition-sums-characteristic-polynomials", "transposition_sums_characteristic_polynomials", "The characteristic polynomials of two sums of transpositions",
                    All(Vars(vs, vt), And(Eq(C("det", Minus(Times(vs, vE), Times(vt, vA))),
                        Times(Minus(Pow(vs, D(2)), Times(D(9), Pow(vt, D(2)))), Pow(Minus(Pow(vs,
                        D(2)), Times(D(3), Pow(vt, D(2)))), D(2)))), Eq(C("det", Minus(Times(vs, vE),
                        Times(vt, vC))), Times(Pow(vs, D(4)), Minus(Pow(vs, D(2)), Times(D(9), Pow(vt,
                        D(2)))))))),
                    "The determinants are homogeneous of degree six in s and t. For t = 1 they are the characteristic polynomials of A and of C.",
                    "These are Omega.ThreeLetterTranslations.det_twoSwaps and det_threeSwaps."),
                Law("block-moments-from-three-traces", "block_moments_from_three_traces", "Three traces give the moments of all blocks up to the factors three and six",
                    All(Vars(va, vb, vw), And(Eq(Minus(C("one", va, vb, vw), C("cyc", va, vb, vw)),
                        Times(D(3), vw)), Eq(Plus(Plus(C("one", va, vb, vw), Times(D(2), C("cyc", va,
                        vb, vw))), Times(D(3), C("swap", va, vb))), Times(D(6), va)),
                        Eq(Minus(Plus(C("one", va, vb, vw), Times(D(2), C("cyc", va, vb, vw))),
                        Times(D(3), C("swap", va, vb))), Times(D(6), vb)))),
                    "The moment w is multiplied by three and the values a and b by six, so no division is needed.",
                    "This is Omega.ThreeTraces.recover."),
                Law("block-discriminant-from-traces", "block_discriminant_from_traces", "The discriminant of the block from traces",
                    All(Vars(va, vb, vs, vt), Eq(Minus(Times(D(6), Minus(C("one", Pow(va, D(2)),
                        Pow(vb, D(2)), Plus(Pow(vs, D(2)), Pow(vt, D(2)))), C("cyc", Pow(va, D(2)),
                        Pow(vb, D(2)), Plus(Pow(vs, D(2)), Pow(vt, D(2)))))), Pow(Minus(C("one", va,
                        vb, Plus(vs, vt)), C("cyc", va, vb, Plus(vs, vt))), D(2))), Times(D(9),
                        Pow(Minus(vs, vt), D(2))))),
                    "The values a and b cancel. s and t are the two values of the block.",
                    "This is Omega.ThreeTraces.discriminant."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
