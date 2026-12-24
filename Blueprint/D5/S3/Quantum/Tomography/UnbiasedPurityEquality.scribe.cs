using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Tomography;

internal sealed class UnbiasedPurityEqualityDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef WuYuMolmer =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/wuyumolmer2009entropic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Outside dimension two, the joint purity bound for two mutually unbiased bases is attained only at the basis projectors.",
        H("States attaining the joint purity bound of two unbiased bases"),
        Blocks(Describe.Lean(
            DescribeId.Create("unbiased-purity-sum-equality"),
            DeclarationHandle.Create("D5/S3/Quantum/Tomography/UnbiasedPurityEquality.unbiased_purity_sum_equality"),
            H("The bound and its equality case"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(WuYuMolmer),
            Blocks(
                Paragraph(Text(
                    "A rank-one context of dimension d is an orthonormal basis of complex d-space, recorded by the d projectors onto its "
                    + "vectors, written here B(j) and C(k). The number overlap(B, C, j, k) is the real part of the trace of B(j)C(k), the squared "
                    + "modulus of the inner product of the two basis vectors, so the hypothesis says that the bases are mutually unbiased. "
                    + "For a density matrix ρ, the real part of the trace of B(j)ρ is the probability of outcome j in the first basis. The first "
                    + "inequality needs only that ρ is Hermitian of trace one. For density matrices it is the case of two bases of Theorem 1 of Wu, Yu "
                    + "and Mølmer. The description of the equality case is derived here.")),
                Paragraph(Text(
                    "Write a(i) and b(j) for the numbers Tr(B(i)ρ) and Tr(C(j)ρ), and let R be ρ minus its diagonal parts in the two bases plus "
                    + "1/d times the identity. Unbiasedness makes R orthogonal to all 2d projectors, so the squared Hilbert-Schmidt norm of R is the "
                    + "difference of the two sides of the first inequality. The purity Tr(ρρ) is the sum over i and j of Tr(B(i)ρC(j)ρ). "
                    + "If ρ is positive semidefinite, each term is at most a(i)b(j), and these products add up to 1. This gives the second inequality.")),
                Paragraph(Text(
                    "Suppose that ρ is positive semidefinite and the total is 1 + 1/d. Then the purity is 1, so every term equals a(i)b(j), and R = 0. The equation R = 0 gives "
                    + "B(i)ρC(j) = (a(i) + b(j) - 1/d)B(i)C(j). With x(i) = d a(i) and y(j) = d b(j), comparing the two expressions for the terms "
                    + "gives d x(i)y(j) = (x(i) + y(j) - 1)^2 for all i and j. The x(i) have mean 1, and so do the y(j). If no x(i) and no y(j) equals 1, some x(i) lies below "
                    + "1 and some above, so both roots of the quadratic occur. Their sum 2 + (d - 2)y(j) does not depend on j. As d is not 2, all "
                    + "y(j) agree and equal their mean 1, a contradiction. If some y(j) equals 1, then d x(i) = x(i)^2, so each a(i) is 0 or 1 "
                    + "and one of them is 1. A state of purity 1 with a(i) = 1 is B(i). The case x(i) = 1 is symmetric. Conversely, for the state B(i) the "
                    + "two sums are 1 and 1/d.")),
                Paragraph(Text(
                    "Dimension two must be excluded. For the standard and the Hadamard basis the pure state with amplitudes 3/5 and 4/5 has "
                    + "probabilities 9/25, 16/25 and 49/50, 1/50. The squares add up to 3/2 = 1 + 1/2, and the state belongs to neither basis. "
                    + "More generally, in dimension two all pure states on the great circle of the Bloch sphere through the two bases attain the bound.")),
                Paragraph(Text(
                    "The other hypotheses are needed too, as examples computed by hand show. Without positivity, take d = 3 and let ρ be "
                    + "diagonal in the first basis. The entries 2/3, 2/3, -1/3 give trace 1, purity 1 and total 1 + 1/3, but ρ is not a projector, "
                    + "so the equality criterion fails. The entries 2, -1, 0 give purity 5, so the second inequality fails. Without unbiasedness, "
                    + "take C = B and d at least 2. A projector of the basis then has total 2, which exceeds 1 + 1/d."))),
            DescribeRole.Theorem))));

    private static Formula X(string name) => F.Id(name);
    private static Formula Word(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Nat => Seq(Mathbb, Grp(X("N")));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Word(name), [.. args]);
    private static Formula FinD => Call("Fin", X("d"));
    private static Formula MatD => Call("Matrix", FinD, FinD, Seq(Mathbb, Grp(X("C"))));
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) => new Formula.Logic(Par(a), op, Par(b));
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula AtMost(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula InverseD => new Formula.Fraction(D(1), X("d"));
    private static Formula RealTrace(Formula body) => Call("Re", Call("Tr", body));
    private static Formula Projector(string basis, string index) => new Formula.Apply(X(basis), [X(index)]);
    private static Formula SquareSum(string basis, string index) => Seq(
        new Formula.Subscript(Sum, Seq(X(index), InMacro, Sp, FinD)), Sp,
        new Formula.Power(RealTrace(Seq(Projector(basis, index), Sp, Rho)), D(2)));

    private static Formula Statement()
    {
        Formula total = Seq(SquareSum("B", "j"), Plus, SquareSum("C", "k"));
        Formula purity = Seq(RealTrace(Seq(Rho, Sp, Rho)), Plus, InverseD);
        Formula top = Seq(D(1), Plus, InverseD);
        Formula attained = Logic(Equal(total, top), FormulaLogicOperator.Iff, Logic(
            Some("j", FinD, Equal(Rho, Projector("B", "j"))), FormulaLogicOperator.Or,
            Some("k", FinD, Equal(Rho, Projector("C", "k")))));
        Formula conclusion = new Formula.Aligned([
            Seq(Par(AtMost(total, purity)), Sp, Land),
            Seq(Open, Call("PosSemidef", Rho), Sp, Rightarrow, Sp, Open, Par(AtMost(purity, top)), Sp, Land),
            Seq(Par(Logic(new Formula.Relation(X("d"), FormulaRelationOperator.NotEqual, D(2)),
                FormulaLogicOperator.Implies, attained)), Close, Close),
        ]);
        Formula unbiased = All("j", FinD, All("k", FinD,
            Equal(Call("overlap", X("B"), X("C"), X("j"), X("k")), InverseD)));
        Formula state = Logic(Call("IsHermitian", Rho), FormulaLogicOperator.And, Equal(Call("Tr", Rho), D(1)));
        return new Formula.Aligned([
            Seq(Forall, Sp, X("d"), InMacro, Sp, Nat, Comma, Sp, Forall, Sp, X("B"), Comma, X("C"), InMacro, Sp,
                Call("RankOneContext", X("d")), Comma, Sp, Par(unbiased), Sp, Rightarrow),
            Seq(Forall, Sp, Rho, InMacro, Sp, MatD, Comma, Sp, Par(state), Sp, Rightarrow),
            conclusion,
        ]);
    }
}
