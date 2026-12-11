using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class FivePrimePhaseLawDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For each natural number b ≥ 6, set m = 5b+2 and λ = stretch(m) = 2(mF₀(m)−F₁(m))/((m−1)Z(m)), where Z(m) = F₀(m)+576(m−2)(m−7) and F₀ and F₁ are the ambient density and energy-weighted density means.",
        H("Finite stretched phase law for intersecting rows and columns"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-five-prime-stretched-phase-law"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseLaw.finite_five_prime_stretched_phase_law"),
                H("Exact finite stretched moments"),
                StatementSource.FromAuthor(Disp(PhaseLaw())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(StrataLint.Scribe.DefinitionDsl.Text("The set I has m slots. The labels B and C index the rows R(r) and columns K(c), and A = Fin(k) labels the atoms. The weights w are real and the phases z are complex eleventh roots of unity. The five positions of each row and the 2b+1 positions of each column have product one. Positive and negative powers in the energy expansion are indexed by ordered words of equal length.")),
                    Paragraph(StrataLint.Scribe.DefinitionDsl.Text("A nonzero lattice term in a difference readout at degree at most four uses both marked positions in distinct rows and occurs at degree four. Its two words each enumerate the four remaining positions of one row, giving (4!)² = 576. For a sum readout the exponent has augmentation two, including when the two marked positions coincide.")),
                    Paragraph(StrataLint.Scribe.DefinitionDsl.Text("The correcting density sums 576 times the squared phase difference over unordered pairs of slots in distinct rows. Its equal ordered-pair expression uses 576(1−zᵢ conj(zⱼ)) per oriented pair. Its expectation is C and its difference readout cancels the extra 576 by orthogonality of short characters.")),
                    Paragraph(StrataLint.Scribe.DefinitionDsl.Text("On the full torus, relabelling the root draws and averaging over labelled permutations gives each distinct conjugate readout the value (F₁−mF₀)/(m(m−1)). Dividing the corrected density by its positive total yields the claimed weights and the normalized moment −λ/(2m)."))),
                DescribeRole.Theorem))));

    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(V(name), [.. args]);
    private static Formula And(Formula left, Formula right) => Seq(left, Sp, Land, Sp, right);
    private static Formula Parens(Formula value) => Seq(Open, value, Close);

    private static Formula PhaseLaw()
    {
        Formula a = V("a"), i = V("i"), j = V("j"), r = V("r"), c = V("c");
        Formula atoms = V("A"), slots = V("I"), m = V("m");
        Formula lambda = Call("stretch", m);
        Formula weight = Call("w", a), zi = Call("z", a, i), zj = Call("z", a, j);
        Formula unit = All(atoms, All(slots, Equal(new Formula.Absolute(zi), D(1)), i), a);
        Formula roots = All(atoms, All(slots, Equal(new Formula.Power(zi, D(1, 1)), D(1)), i), a);
        Formula rows = All(atoms, All(V("B"), Equal(Total(Prod, i, Call("R", r), zi), D(1)), r), a);
        Formula columns = All(atoms, All(V("C"), Equal(Total(Prod, i, Call("K", c), zi), D(1)), c), a);
        Formula nonnegative = All(atoms, Seq(D(0), Sp, Leq, Sp, weight), a);
        Formula mass = Equal(Total(Sum, a, atoms, weight), D(1));
        Formula difference = All(slots, Seq(i, Sp, Neq, Sp, j, Sp, Rightarrow, Sp,
            Equal(Total(Sum, a, atoms, Seq(weight, Sp, zi, Sp, Overline, Grp(zj))),
                Seq(Minus, new Formula.Fraction(lambda, Seq(D(2), Sp, m))))), i, j);
        Formula ordinary = All(slots,
            Equal(Total(Sum, a, atoms, Seq(weight, Sp, zi, Sp, zj)), D(0)), i, j);
        Formula stretch = Seq(new Formula.Fraction(D(3, 6), D(3, 1)), Sp, Lt, Sp, lambda);
        Formula conditions = And(nonnegative, And(mass, And(unit, And(roots, And(rows, And(columns,
            And(difference, ordinary)))))));
        return Seq(D(6), Sp, Leq, Sp, V("b"), Sp, Rightarrow, Sp,
            Parens(And(stretch, Seq(Exists, Sp, V("k"), Comma, Sp, V("w"), Comma, Sp, V("z"),
                Comma, Sp, Parens(conditions)))));
    }

    private static Formula Equal(Formula left, Formula right) => Seq(left, Sp, Eq, Sp, right);
    private static Formula All(Formula domain, Formula body, params Formula[] indices) =>
        Parens(Seq(Forall, Sp,
            Seq(indices.SelectMany((index, i) => i == 0 ? new[] { index } : new[] { Comma, Sp, index }).ToArray()),
            Sp, InMacro, Sp, domain, Comma, Sp, body));
    private static Formula Total(Formula op, Formula index, Formula domain, Formula value) =>
        Seq(new Formula.Subscript(op, Seq(index, Sp, InMacro, Sp, domain)), Sp, value);
}
