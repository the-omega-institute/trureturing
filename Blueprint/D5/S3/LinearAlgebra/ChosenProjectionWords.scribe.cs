using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class ChosenProjectionWordsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/ChosenProjectionWords";

    public DocumentDefinition Create()
    {
        Formula vD = F.Id("D");
        Formula vN = F.Id("N");
        Formula vP = F.Id("P");
        Formula vQ = F.Id("Q");
        Formula vS = F.Id("S");
        Formula vU = F.Id("U");
        Formula vV = F.Id("V");
        Formula vW = F.Id("W");
        Formula vX = F.Id("X");
        Formula vf = F.Id("f");
        Formula vg = F.Id("g");
        Formula vh = F.Id("h");
        Formula vn = F.Id("n");
        Formula vs = F.Id("s");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Two fixed words in composition and one negation give the intersection and the sum of any two linear subspaces of the three-dimensional space over the field with four elements, each given by one chosen projection.",
            H("Intersections and sums of subspaces by words in composition and one negation"),
            Blocks(
                Paragraph(Text("Let F be the field with four elements. Matrices of size three over F act on column vectors, and im(X) is the set of the values of X. A projection is a matrix P with P P = P. The negation neg(X) is 1 - X for a projection X and X for every other matrix.")),
                Paragraph(Text("For projections P and Q let W = neg(P) Q P Q, meet(P, Q) = Q P Q neg(W) and join(P, Q) = neg(neg(W) neg(P) neg(Q) neg(P)). onto(X, S) says that X is a projection with im(X) = S. There are 44 chosen projections proj(U), one for each linear subspace U, and comp(U) is the subspace whose chosen projection is 1 - proj(U).")),
                Paragraph(Text("goodMeet(P, Q) says that P and Q are not projections onto two different planes for which (1 - P)(1 - Q) has the trace one, and goodJoin(P, Q) that they are not projections onto two different lines for which P Q has the trace one. Affine subspaces are not covered. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("negation-laws", "negation_laws", "The negation",
                    And(All(vX, If(Eq(Times(vX, vX), vX), And(Eq(C("neg", vX), Minus(D(1), vX)),
                        Eq(Times(C("neg", vX), C("neg", vX)), C("neg", vX))))), All(vX, If(Ne(Times(vX,
                        vX), vX), Eq(C("neg", vX), vX))), All(vX, Eq(C("neg", C("neg", vX)), vX)),
                        All(Vars(vg, vh, vX), If(And(Eq(Times(vg, vh), D(1)), Eq(Times(vh, vg), D(1))),
                        Eq(C("neg", Times(Times(vg, vX), vh)), Times(Times(vg, C("neg", vX)), vh)))),
                        All(vX, Eq(C("neg", C("transpose", vX)), C("transpose", C("neg", vX))))),
                    "The negation commutes with every change of basis, so it does not prefer the coordinate axes.",
                    "These are Omega.F4Subspace.M3.neg_of_idempotent, neg_idempotent, neg_of_not_idempotent, neg_neg, neg_conj and neg_transpose."),
                Law("linear-subspace-has-one-chosen-projection", "linear_subspace_has_one_chosen_projection", "One chosen projection for each linear subspace",
                    And(All(vS, If(And(C("linear", vS), C("decided", vS)), Some(vU, And(Eq(vS,
                        C("im", C("proj", vU))), All(vV, If(Eq(vS, C("im", C("proj", vV))), Eq(vV,
                        vU))))))), All(vU, And(Eq(Times(C("proj", vU), C("proj", vU)), C("proj", vU)),
                        C("linear", C("im", C("proj", vU))), Eq(C("neg", C("proj", vU)), C("proj",
                        C("comp", vU))))), All(Vars(vU, vV), Same(Eq(C("code", vU), C("code", vV)),
                        Eq(vU, vV))), All(vn, Same(Some(vU, Eq(C("code", vU), vn)), Lt(vn, D(4, 4))))),
                    "linear(S) says that S contains zero and is closed under sums and multiples, and decided(S) that membership in S is decided. code numbers the 44 subspaces.",
                    "These are Omega.F4Subspace.Subspace.exists_unique_of_linear, idempotent, neg_projection, code_eq_iff, exists_code_iff and Omega.F4Subspace.isLinear_image."),
                Law("words-give-intersection-and-sum", "words_give_intersection_and_sum", "Two words for the intersection and the sum",
                    All(Vars(vU, vV), And(C("onto", C("meet", C("proj", vU), C("proj", vV)),
                        C("cap", C("im", C("proj", vU)), C("im", C("proj", vV)))), C("onto", C("join",
                        C("proj", vU), C("proj", vV)), Plus(C("im", C("proj", vU)), C("im", C("proj",
                        vV)))))),
                    "cap(S, T) is the intersection. The values of the words need not be chosen projections again.",
                    "These are Omega.F4Subspace.Subspace.meet_projects and join_projects."),
                Law("words-of-commuting-projections", "words_of_commuting_projections", "The words for commuting projections",
                    And(All(Vars(vP, vQ), If(And(Eq(Times(vP, vP), vP), Eq(Times(vQ, vQ), vQ),
                        Eq(Times(vP, vQ), Times(vQ, vP))), And(Eq(C("meet", vP, vQ), Times(vP, vQ)),
                        Eq(C("join", vP, vQ), Minus(D(1), Times(Minus(D(1), vP), Minus(D(1), vQ))))))),
                        All(vD, If(And(C("diagonal", vD), Eq(Times(vD, vD), vD)), Some(vU, Eq(C("proj",
                        vU), vD))))),
                    "Diagonal projections have entries zero and one only, and they commute.",
                    "These are Omega.F4Subspace.words_of_commute and Omega.F4Subspace.Subspace.exists_projection_eq_diagonal."),
                Law("words-valid-iff-trace-condition", "words_valid_iff_trace_condition", "The exact condition for arbitrary projections",
                    All(Vars(vP, vQ), If(And(Eq(Times(vP, vP), vP), Eq(Times(vQ, vQ), vQ)),
                        And(Same(C("onto", C("meet", vP, vQ), C("cap", C("im", vP), C("im", vQ))),
                        C("goodMeet", vP, vQ)), Same(C("onto", C("join", vP, vQ), Plus(C("im", vP),
                        C("im", vQ))), C("goodJoin", vP, vQ))))),
                    "cap(S, T) is the intersection. The exceptions of the first word concern planes only, those of the second word lines only.",
                    "These are Omega.F4Subspace.meet_projects_iff and join_projects_iff."),
                Law("words-cannot-be-nested", "words_cannot_be_nested", "Nested words can fail",
                    Not(All(Vars(vU, vV, vW), C("onto", C("join", C("meet", C("proj", vU),
                        C("proj", vV)), C("proj", vW)), Plus(C("im", C("meet", C("proj", vU), C("proj",
                        vV))), C("im", C("proj", vW)))))),
                    "The value of the inner word is a projection, but it need not be a chosen one.",
                    "This is Omega.F4Subspace.Subspace.join_meet_fails."),
                Law("no-complemented-choice-is-closed", "no_complemented_choice_is_closed", "No choice that contains complements is closed",
                    All(Vars(vs, vN, vf), If(And(C("choice", vs), C("equivariant", vN)),
                        And(Not(All(Vars(vU, vV), Some(vW, And(Eq(C("word", vf, vN, C("s", vU), C("s",
                        vV)), C("s", vW)), C("onto", C("word", vf, vN, C("s", vU), C("s", vV)),
                        Plus(C("im", C("s", vU)), C("im", C("s", vV)))))))), Not(All(Vars(vU, vV),
                        Some(vW, And(Eq(C("word", vf, vN, C("s", vU), C("s", vV)), C("s", vW)),
                        C("onto", C("word", vf, vN, C("s", vU), C("s", vV)), C("cap", C("im", C("s",
                        vU)), C("im", C("s", vV))))))))))),
                    "choice(s) says that s chooses one projection for each of the 44 subspaces and that 1 - X of a chosen projection is chosen. equivariant(N) says that the operation N commutes with changes of basis. word(f, N, P, Q) is the value of an expression f in P, Q, products, sums, scalars and N.",
                    "These are Omega.F4Subspace.IsChoice.sum_not_closed and meet_not_closed."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula body) => new Formula.Not(Grp(Seq(Open, body, Close)));
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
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
