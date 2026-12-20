using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels;

internal sealed class ChoiTracePreservingAffineDimensionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/QuantumChannels/ChoiTracePreservingAffineDimension.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The output partial trace imposes an affine constraint on Hermitian Choi matrices. Its identity fiber represents the trace-preserving constraint.",
        H("The affine dimension of the Hermitian Choi trace constraint"),
        Blocks(
            Node("hermitianOutputTrace", "The output partial trace", OutputTrace(),
                "The row and column tensor factors are output then input. The sum over the matched output indices preserves adjoints and is real-linear.",
                DescribeRole.Definition),
            Node("partial_trace_fiber", "Dimension and translation of every fiber", Fiber(),
                "Take finite input and output index sets a and b, with b nonempty. Tensor with a rank-one diagonal projector on b to lift any Hermitian target Y. Real rank-nullity uses the existing Hermitian dimension theorem after reindexing. Subtract any lift X0 of Y to identify the fiber with the kernel K of the output partial trace T.",
                DescribeRole.Theorem),
            Node("choi_partial_trace_eq_one_iff", "The identity marginal and trace preservation", TracePreserving(),
                "For each input matrix unit, the corresponding marginal entry is the trace of its image. The matrix units span the input matrix space, so their trace equations imply trace preservation for every input. Conversely, trace preservation implies those entrywise equations.",
                DescribeRole.Theorem),
            Node("trace_preserving_choi_fiber", "Affine space of trace-preserving Hermitian Choi matrices", Combined(),
                "Apply the fiber theorem at the identity. The identity marginal criterion identifies its elements with trace-preserving maps. The existing Choi equivalence reconstructs a map for every matrix in that fiber after swapping the input and output factors.",
                DescribeRole.Theorem))));

    private static DocumentBlock.Describe Node(string name, string title, Formula statement, string proof,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create("choi-trace-affine-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(proof))), role);

    private static Formula Call(string name, params Formula[] args) =>
        args.Length == 0 ? F.Id(name) : new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Par(Formula x) => Seq(Open, x, Close);
    private static Formula All(Formula x, Formula type, Formula body) =>
        Seq(Forall, Sp, x, Colon, Sp, type, Comma, Sp, Par(body));
    private static Formula Some(Formula x, Formula type, Formula body) =>
        Seq(Exists, Sp, x, Colon, Sp, type, Comma, Sp, Par(body));
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.And, Par(b));
    private static Formula Card(Formula x) => Call("card", x);
    private static Formula Sq(Formula x) => new Formula.Power(x, D(2));

    private static Formula OutputTrace()
    {
        Formula a = F.Id("a"), b = F.Id("b"), x = F.Id("X");
        Formula domain = Call("HermitianMatrix", Seq(b, Sp, Times, Sp, a));
        Formula codomain = Call("HermitianMatrix", a);
        Formula body = And(new Formula.Relation(Call("hermitianOutputTrace", a, b),
                FormulaRelationOperator.MemberOf, Call("RealLinearMaps", domain, codomain)),
            All(x, domain, Eq(Call("hermitianOutputTrace", a, b, x), Call("traceLeft", x))));
        return All(a, Call("Type"), All(b, Call("Type"),
            Brackets([Call("Fintype", b)], body)));
    }

    private static Formula Fiber()
    {
        Formula a = F.Id("a"), b = F.Id("b"), y = F.Id("Y");
        Formula origin = new Formula.Subscript(F.Id("X"), D(0));
        Formula T = Call("hermitianOutputTrace", a, b);
        Formula K = Call("ker", T);
        Formula rank = Eq(Call("dimReal", K), Seq(Sq(Par(Seq(Card(b), Card(a)))), Minus, Sq(Card(a))));
        Formula h = F.Id("h");
        Formula translation = Eq(Call("fiber", T, y),
            Call("SetRange", LambdaOf(h, K, Seq(origin, Plus, Call("val", h)))));
        Formula body = new Formula.Logic(rank, FormulaLogicOperator.And,
            Seq(Exists, Sp, origin, Colon, Sp, Call("HermitianMatrix", Seq(b, Sp, Times, Sp, a)), Comma, Sp,
                new Formula.Logic(Eq(new Formula.Apply(T, [origin]), y), FormulaLogicOperator.And, translation)));
        return All(a, Call("Type"), All(b, Call("Type"),
            Brackets([Call("Fintype", a), Call("Fintype", b), Call("Nonempty", b)],
                All(y, Call("HermitianMatrix", a), body))));
    }

    private static Formula TracePreserving()
    {
        Formula a = F.Id("a"), b = F.Id("b"), f = F.Id("F"), x = F.Id("X");
        Formula mapType = Call("MatrixMap", a, b, Seq(Mathbb, Grp(F.Id("C"))));
        Formula body = new Formula.Logic(
            Eq(Call("traceLeft", Call("Choi", f)), Call("identity", a)),
            FormulaLogicOperator.Iff,
            All(x, Call("Matrix", a, a, Seq(Mathbb, Grp(F.Id("C")))),
                Eq(Call("trace", Call("apply", f, x)), Call("trace", x))));
        return All(a, Call("Type"), All(b, Call("Type"),
            Brackets([Call("Fintype", a), Call("Fintype", b), Call("DecidableEq", a)],
                All(f, mapType, body))));
    }

    private static Formula Combined()
    {
        Formula a = F.Id("a"), b = F.Id("b"), f = F.Id("F"), x = F.Id("X"), j = F.Id("J");
        Formula complex = Seq(Mathbb, Grp(F.Id("C")));
        Formula hermitian = Call("HermitianMatrix", Seq(b, Sp, Times, Sp, a));
        Formula origin = new Formula.Subscript(F.Id("X"), D(0));
        Formula h = F.Id("h");
        Formula T = Call("hermitianOutputTrace", a, b);
        Formula K = Call("ker", T);
        Formula rank = Eq(Call("dimReal", K), Seq(Sq(Par(Seq(Card(b), Card(a)))), Minus, Sq(Card(a))));
        Formula preserves = All(x, Call("Matrix", a, a, complex),
            Eq(Call("trace", Call("apply", f, x)), Call("trace", x)));
        Formula source = Seq(OpenBrace, new Formula.Relation(j, FormulaRelationOperator.MemberOf, hermitian), Sp, Mid, Sp,
            Some(f, Call("MatrixMap", a, b, complex),
                And(Eq(Call("Choi", f), Call("val", j)), preserves)), CloseBrace);
        Formula target = Call("SetRange", LambdaOf(h, K, Seq(origin, Plus, Call("val", h))));
        return All(a, Call("Type"), All(b, Call("Type"),
            Brackets([Call("Fintype", a), Call("Fintype", b), Call("Nonempty", b),
                Call("DecidableEq", a)],
                And(rank, Some(origin, hermitian, Eq(source, target))))));
    }

    private static Formula LambdaOf(Formula variable, Formula type, Formula body) =>
        Seq(LambdaLower, Sp, variable, Colon, Sp, type, Sp, Mapsto, Sp, Par(body));

    private static Formula Brackets(IReadOnlyList<Formula> instances, Formula body)
    {
        var parts = new List<Formula>();
        foreach (var instance in instances)
            parts.AddRange([OpenBracket, instance, CloseBracket, Sp]);
        parts.Add(body);
        return Seq([.. parts]);
    }
}
