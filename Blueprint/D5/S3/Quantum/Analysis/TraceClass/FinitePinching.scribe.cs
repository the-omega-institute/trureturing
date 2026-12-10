using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.TraceClass;

internal sealed class FinitePinchingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The trace norm of a finite orthogonal pinching.",
        H("Finite orthogonal pinching"),
        Blocks(Describe.Lean(
            DescribeId.Create("finite-orthogonal-pinching-trace-norm"),
            DeclarationHandle.Create("D5/S3/Quantum/Analysis/TraceClass/FinitePinching.norm_sum_compress_eq_and_le"),
            H("Exact block trace norms and collective contraction"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/HilbertOperators/banidomi2020norm")),
            Blocks(
                Paragraph(Text("Let H be a complete complex Hilbert space, I a finite index type, P a family of bounded self-adjoint idempotents with P_i P_j = 0 for distinct indices, and T an arbitrary trace-class operator. The bundled compression has underlying operator X_i = P_i T P_i. Both the norm of the sum of the X_i and each block norm are trace norms. The theorem gives equality between the norm of the sum and the sum of the norms, and bounds their common value by the trace norm of T.")),
                Paragraph(Text("The equality and contraction are classical. The cited direct-sum formula and equation (4), p. 1042, give the two trace-norm relations at p = 1 for finite operator matrices over a common separable Hilbert space. Proposition 2.2(iv) of the partial-pinching reference gives contractivity on symmetrically normed ideals on an infinite-dimensional separable Hilbert space. Its orthogonal projection family is nontrivial and may omit the complementary subspace. See "), Ref("D5/L/HilbertOperators/chiumiento2013geometry"), Text(". The Lean proof below works on any complete complex Hilbert space and covers partial and empty finite projection families.")),
                Paragraph(Text("Take A_i to be the adjoint of the polar factor of X_i. The real trace of A_i X_i gives the trace norm of X_i. Put B_i = P_i A_i P_i and W = sum_i B_i. In W* W the mixed products vanish. Each B_i* B_i is bounded above by P_i, and the sum of the P_i is a projection bounded above by the identity. Thus W has operator norm at most one. Cyclicity and the support of the B_i give the same real trace pairing with W on T and on the sum of the X_i. The pairing equals the sum of the individual trace norms in each case. The trace-pairing bound gives both lower estimates for the two input norms, and the trace-norm triangle inequality gives the reverse estimate for the block sum.")),
                Paragraph(Text("The family can leave a complementary subspace, since the proof only requires the sum of the projections to be bounded by the identity. The finite index type supplies the finite sums and may be empty. Completeness and the complex scalar field are the hypotheses of the trace-class, adjoint and polar-decomposition interfaces used here. Trace-class membership supplies the bundled blocks and the finite trace pairings. For a spectral partition, the projections of its disjoint cells satisfy the hypotheses, so the estimate applies to the unread output and to differences of trace-class inputs.")),
                Paragraph(Text("The following hand calculations are uncompiled examples. On the complex plane with two coordinates, the single projection onto the first coordinate and T equal to that projection attain the constant one with a nonzero complementary subspace. Two copies of the identity on the complex line with T equal to the identity give a block norm sum of two, showing the role of pairwise orthogonality. On the same line P equal to twice the identity gives a block norm of four and shows the role of idempotence. On the complex plane with two coordinates, the idempotent with rows (1, 2) and (0, 0) has trace norm sqrt(5). Taking T equal to the identity gives P T P = P and input trace norm two, showing the role of self-adjointness."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula h = F.Id("H"), index = F.Id("I"), p = F.Id("P"), t = F.Id("T");
        Formula i = F.Id("i"), j = F.Id("j");
        Formula pi = Call("apply", p, i), pj = Call("apply", p, j);
        Formula block = Call("compress", pi, t);
        Formula sumOfNorms = SumOver(i, index, TraceNorm(block));
        Formula projections = All([new(FormulaIdentifier.Create("i"), index)],
            Call("IsStarProjection", pi));
        Formula orthogonal = All([new(FormulaIdentifier.Create("i"), index),
                new(FormulaIdentifier.Create("j"), index)],
            Implies(new Formula.Relation(i, FormulaRelationOperator.NotEqual, j),
                Equal(new Formula.Binary(pi, FormulaBinaryOperator.Multiply, pj), D(0))));
        return All([
            new(FormulaIdentifier.Create("H"), F.Id("CompleteComplexHilbertSpace")),
            new(FormulaIdentifier.Create("I"), F.Id("FiniteType")),
            new(FormulaIdentifier.Create("P"), Call("BoundedComplexOperatorFamily", index, h)),
            new(FormulaIdentifier.Create("T"), Call("TraceClass", h))],
            Implies(And(projections, orthogonal),
                And(Equal(TraceNorm(SumOver(i, index, block)), sumOfNorms),
                    new Formula.Relation(sumOfNorms, FormulaRelationOperator.LessThanOrEqual, TraceNorm(t)))));
    }

    private static Formula All(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Implies(Formula premise, Formula consequence) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, consequence);

    private static Formula SumOver(Formula i, Formula index, Formula body) =>
        Seq(Sum, Underscore, Grp(i, Sp, InMacro, Sp, index), Sp, Grp(body));

    private static Formula TraceNorm(Formula body) => Seq(new Formula.Norm(body), Underscore, Grp(D(1)));
}
