using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.TraceClass;

internal sealed class TruncationCountDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite orthonormal mode counts from two norm errors.",
        H("A Hilbert-Schmidt bound for truncated modes"),
        Blocks(Describe.Lean(
            DescribeId.Create("hilbert-schmidt-truncation-count"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Analysis/TraceClass/TruncationCount.card_mul_sq_retention_le_tsum"),
            H("Count from retained norm"), StatementSource.FromAuthor(Endpoint()),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text("Let H be a complete complex Hilbert space and v a finite orthonormal family indexed by I. Let h be a Hilbert basis of H indexed by a set w of vectors in H. Let U, P and Q be bounded complex linear operators on H with norm(U) and norm(P) at most one. Assume nonnegative real a and b with a+b at most one. For each i, assume norm(U(v(i))) equals one, norm(v(i)-Q(v(i))) is at most a, and norm(U(v(i))-P(U(v(i)))) is at most b. Assume that the squares of the norms of P(U(Q(h(j)))) are summable over j in w.")),
                Paragraph(Text("Contractivity propagates the first error through P and U. The triangle inequality then gives retained norm at least 1-a-b for every mode. Squaring and summing over the family bounds the resulting count by a partial sum on an extended Hilbert basis. Basis independence identifies the full square sum on that basis with the given one. In the Cauchy window count the two errors come from input and output frequency truncation."))),
            DescribeRole.Theorem))));

    private static Formula Endpoint()
    {
        Formula i = F.Id("I"), w = F.Id("w"), j = F.Id("j");
        Formula a = F.Id("a"), b = F.Id("b"), h = F.Id("h");
        Formula p = F.Id("P"), u = F.Id("U"), q = F.Id("Q");
        Formula retained = Call("square", Sub(Sub(Num(1), a), b));
        Formula lhs = new Formula.Binary(Call("card", i), FormulaBinaryOperator.Multiply, retained);
        Formula column = new Formula.Apply(p, [new Formula.Apply(u, [new Formula.Apply(q, [
            new Formula.Apply(h, [j])])])]);
        Formula rhs = Call("tsum", new Formula.Sequence(Call("square", Call("norm", column)), j, w));
        return new Formula.Relation(lhs, FormulaRelationOperator.LessThanOrEqual, rhs);
    }

    private static Formula Sub(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
}
