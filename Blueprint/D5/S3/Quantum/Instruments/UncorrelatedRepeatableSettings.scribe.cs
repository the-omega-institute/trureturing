using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Instruments;

internal sealed class UncorrelatedRepeatableSettingsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A family of repeatable two-valued measurements, each of which leaves every other one with probability 1/2 for both outcomes, has at most d^2 - 1 members in complex dimension d >= 1, and a nonempty family has at most d^2 - 2 when d is odd.",
        H("Pairwise uncorrelated repeatable settings"),
        Blocks(Describe.Lean(
            DescribeId.Create("uncorrelated-settings-card"),
            DeclarationHandle.Create("D5/S3/Quantum/Instruments/UncorrelatedRepeatableSettings.uncorrelated_settings_card"),
            H("Counting settings, and the case of d^2 - 1 settings"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "A setting i is a measurement with two outcomes. Its effects are (1 + A(i))/2 and (1 - A(i))/2, and U(i) and V(i) are the "
                    + "density matrices left after the outcomes + and -. The readings of A(i) on its own two states are 1 and -1, so an "
                    + "immediate repetition gives the same outcome with certainty. The readings of A(j) on the states of a different setting i are 0, so both outcomes of j then have "
                    + "probability 1/2. The span is taken over the complex numbers and finrank is its complex dimension. The sums U(i) + V(i) "
                    + "are Hermitian, so this is also the real dimension of their real span. The quotient 1/d is taken in the complex numbers.")),
                Paragraph(Text(
                    "Half the difference of the readings on U(i) and V(i) is 1 at A(i) and 0 at every other A(j). This gives linear independence. "
                    + "The sum of the two readings is 0 at every A(j), so the span of the A(j) and the span of the sums U(i) + V(i) are orthogonal "
                    + "for the pairing Tr(XY), which is nondegenerate on the space of d by d matrices. The dimension bound follows. These two "
                    + "parts use only the values of the readings.")),
                Paragraph(Text(
                    "Two positive semidefinite matrices whose product has trace 0 have product 0. Applied to U(i) and 1 - A(i), and to V(i) and "
                    + "1 + A(i), this gives U(i)A(i) = U(i) and V(i)A(i) = -V(i), so A(i) commutes with U(i) + V(i). Let there be n = d^2 - 1 "
                    + "settings, with n at least 1. By the dimension bound the sums lie on one line, and since they all have trace 2 they are "
                    + "equal to one matrix T. Every A(i) commutes with T and is orthogonal to T. If T is not a scalar matrix, the matrices that "
                    + "commute with T form a proper subspace, and that subspace contains T, which is not orthogonal to itself. The A(i) then span at "
                    + "most d^2 - 2 dimensions, a contradiction. So T is the scalar matrix of trace 2.")),
                Paragraph(Text(
                    "For T = (2/d)1 the matrix P = (1 + A(i))/2 satisfies (2/d)P = U(i) and U(i)P = U(i), so P is idempotent and has trace d/2. "
                    + "The trace of an idempotent is its rank, so d is even. The equations for the sum and the product with A(i) also give "
                    + "U(i) = (1 + A(i))/d, V(i) = (1 - A(i))/d and A(i)A(i) = 1. With the readings this makes the A(i) Hermitian unitary "
                    + "matrices of trace 0 that are pairwise orthogonal for the trace pairing. In odd dimension the value n = d^2 - 1 is therefore excluded, and the "
                    + "dimension bound leaves n at most d^2 - 2 for a nonempty family.")),
                Paragraph(Text(
                    "The closest result found is Section V of M. Schumacher and G. Alber, Conditions for the existence of positive operator "
                    + "valued measures, arXiv:2310.12302. An optimal (N,2)-POVM with N at most d^2 - 1 exists exactly when there are N isospectral "
                    + "orthonormal Hermitian operators of trace 0 with eigenvalues of modulus 1/sqrt(d), and this forces d to be even. That setting "
                    + "assumes the symmetry conditions of such POVMs. It does not treat separate states after the measurement, the bound by the "
                    + "span of the sums, or the reduction to a scalar T.")),
                Paragraph(Text(
                    "The condition that n is positive excludes only the empty family in dimension 1, where 0 = d^2 - 1. In dimension 1 there is "
                    + "no setting at all, because U(i) and V(i) coincide. In dimension 2 the three Pauli matrices with their eigenprojectors attain d^2 - 1. The "
                    + "theorem does not say that d^2 - 1 is attained for every even d, or d^2 - 2 for any odd d.")),
                Paragraph(Text(
                    "The last two parts need the bounds on A(i), the positivity of the states and their normalization, as a family computed by "
                    + "hand shows. Take d = 3 and eight Hermitian matrices D(i) of trace 0 that are pairwise orthogonal for the trace pairing, "
                    + "scaled so that 1 + D(i) and 1 - D(i) are positive semidefinite, and put q(i) = Tr(D(i)D(i)). "
                    + "With U(i) = (1 + D(i))/3, V(i) = (1 - D(i))/3 and A(i) = 3D(i)/q(i), all conditions hold except the bounds on A(i). With "
                    + "A(i) = D(i), U(i) = 1/3 + D(i)/q(i) and V(i) = 1/3 - D(i)/q(i), all hold except positivity of the states. With "
                    + "A(i) = D(i) and (1 + D(i))/q(i), (1 - D(i))/q(i) as states, all hold except trace 1. Each time there are 8 = d^2 - 1 "
                    + "settings in odd dimension."))),
            DescribeRole.Theorem))));

    private static Formula X(string name) => F.Id(name);
    private static Formula Word(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Word(name), [.. args]);
    private static Formula Set(string name) => Seq(Mathbb, Grp(X(name)));
    private static Formula FinN => Call("Fin", X("n"));
    private static Formula Square => new Formula.Power(X("d"), D(2));
    private static Formula At(string name, string index) => new Formula.Apply(X(name), [X(index)]);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) => new Formula.Logic(Par(a), op, Par(b));
    private static Formula And(Formula a, Formula b) => Logic(a, FormulaLogicOperator.And, b);
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula AtMost(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Less(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Total => Seq(At("U", "i"), Plus, At("V", "i"));

    private static Formula State(string name) => All("i", FinN,
        And(Call("PosSemidef", At(name, "i")), Equal(Call("Tr", At(name, "i")), D(1))));

    private static Formula Readings(string name, Formula own) => All("i", FinN, All("j", FinN,
        Equal(Call("Tr", Seq(At(name, "i"), Sp, At("A", "j"))),
            Call("ite", Equal(X("i"), X("j")), own, D(0)))));

    private static Formula Statement()
    {
        Formula bounds = All("i", FinN, And(
            Call("PosSemidef", Seq(D(1), Minus, At("A", "i"))),
            Call("PosSemidef", Seq(D(1), Plus, At("A", "i")))));
        Formula span = Call("span", Set("C"), Seq(OpenBrace, Total, Sp, Mid, Sp, X("i"), InMacro, Sp, FinN, CloseBrace));
        Formula inverse = Seq(new Formula.Fraction(D(1), X("d")), Sp, Cdot, Sp);
        Formula extremal = All("i", FinN, And(
            Equal(At("U", "i"), Seq(inverse, Par(Seq(D(1), Plus, At("A", "i"))))),
            And(Equal(At("V", "i"), Seq(inverse, Par(Seq(D(1), Minus, At("A", "i"))))),
                Equal(Seq(At("A", "i"), Sp, At("A", "i")), D(1)))));
        Formula positive = Less(D(0), X("n"));
        return new Formula.Aligned([
            Seq(Forall, Sp, X("d"), Comma, X("n"), InMacro, Sp, Set("N"), Comma, Sp, Forall, Sp, X("A"), Comma, X("U"), Comma,
                X("V"), InMacro, Sp, Open, FinN, Sp, To, Sp,
                Call("Matrix", Call("Fin", X("d")), Call("Fin", X("d")), Set("C")), Close, Comma),
            Seq(Par(bounds), Sp, Rightarrow),
            Seq(Par(State("U")), Sp, Rightarrow, Sp, Par(State("V")), Sp, Rightarrow),
            Seq(Par(Readings("U", D(1))), Sp, Rightarrow),
            Seq(Par(Readings("V", Seq(Minus, D(1)))), Sp, Rightarrow),
            Seq(Call("LinearIndependent", Set("C"), X("A")), Sp, Land),
            Seq(Par(AtMost(Seq(X("n"), Plus, Call("finrank", Set("C"), span)), Square)), Sp, Land),
            Seq(Par(Seq(positive, Sp, Rightarrow, Sp, Equal(Seq(X("n"), Plus, D(1)), Square), Sp, Rightarrow, Sp,
                And(Call("Even", X("d")), extremal))), Sp, Land),
            Par(Seq(positive, Sp, Rightarrow, Sp, Call("Odd", X("d")), Sp, Rightarrow, Sp,
                AtMost(Seq(X("n"), Plus, D(2)), Square))),
        ]);
    }
}
