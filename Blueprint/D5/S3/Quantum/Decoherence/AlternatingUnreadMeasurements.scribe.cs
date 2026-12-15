using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Decoherence;

internal sealed class AlternatingUnreadMeasurementsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.";

    private static readonly Formula Index = F.Id("I");
    private static readonly Formula U = F.Id("U");
    private static readonly Formula X = F.Id("X");
    private static readonly Formula Y = F.Id("Y");
    private static readonly Formula N = F.Id("n");
    private static readonly Formula A = F.Id("a");
    private static readonly Formula I = F.Id("i");
    private static readonly Formula J = F.Id("j");
    private static readonly Formula Complex = Seq(Mathbb, Grp(F.Id("C")));
    private static readonly Formula Real = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Matrices = new Formula.Subscript(F.Id("M"), Index);
    private static readonly Formula Vertices = Call("Sum", Index, Index);
    private static readonly Formula Overlap = Apply(F.Id("B"), U);
    private static readonly Formula Gram = Apply(F.Id("G"), U);
    private static readonly Formula Rate = Apply(F.Id("s"), U);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive overlap components govern alternating rank-one unread measurements.",
        H("Alternating Rank-One Unread Measurements"),
        Blocks(
            Paragraph(Text("The finite index type "), Math(Index), Text(" is Lean's coordinate type. "),
                Math(Matrices), Text(" is the space of complex matrices on those labels, and "),
                Math(Call("U", Index)), Text(" is its unitary group. "),
                Math(Call("Diag", F.Id("x"))), Text(" forms a diagonal matrix and "),
                Math(Call("diag", X)), Text(" extracts a diagonal vector. The first pinching is "),
                Math(Equal(Apply(F.Id("E"), X), Call("Diag", Call("diag", X)))), Text(". The map "),
                Math(Equal(Apply(SecondPinching(), X), Multiply(Multiply(Adjoint(U),
                    Apply(F.Id("E"), Multiply(Multiply(U, X), Adjoint(U)))), U))),
                Text(" gives the second pinching for unitary U. The pair map "),
                Math(Equal(T(), Seq(SecondPinching(), Sp, Circ, Sp, F.Id("E")))),
                Text(" is Lean's pairReadout. Powers of the pair map denote function iteration.")),
            Paragraph(Text("The overlap "), Math(Overlap), Text(" has second-basis rows and first-basis columns, with "),
                Math(Equal(new Formula.Subscript(Overlap, Seq(J, I)),
                    new Formula.Power(new Formula.Absolute(new Formula.Subscript(U, Seq(J, I))), D(2)))),
                Text(". The return matrix "), Math(Gram), Text(" is "),
                Math(Multiply(new Formula.Power(Overlap, Seq(Mathrm, Grp(F.Id("T")))), Overlap)),
                Text(". Lean's transitionMatrix gives the real overlap. The coordinate identities use its entrywise complex cast and the resulting Gram matrix. In the spectral estimates both matrices act on real vectors.")),
            Paragraph(Text("The vertices "), Math(Vertices), Text(" are the disjoint column and row copies of "),
                Math(Index), Text(". A positive overlap joins its column to its row, and "),
                Math(Seq(A, Sp, Sim, Sp, F.Id("b"))), Text(" is Lean's SameComponent for that graph. "),
                Math(Columns(A)), Text(" and "), Math(Rows(A)), Text(" are the column and row sets of the component containing "),
                Math(A), Text(". Write "), Math(new Formula.Subscript(I, Seq(Mathrm, Grp(F.Id("col"))))),
                Text(" for the column copy of "), Math(I), Text(". The first-basis component projector "),
                Math(Projector(A)), Text(" is the diagonal indicator of "), Math(Columns(A)),
                Text(". The component mass "), Math(Mass(A, X)), Text(" is "),
                Math(Seq(new Formula.Subscript(Sum, Member(I, Columns(A))), Sp, new Formula.Subscript(X, Seq(I, I)))),
                Text(".")),
            Paragraph(Text("Lean's componentReadout is "),
                Math(Equal(Projection(X), Call("Diag", Seq(I, Sp, Mapsto, Sp,
                    new Formula.Fraction(Mass(ColumnVertex(), X), Cardinality(Columns(ColumnVertex()))))))),
                Text(". For unitary U, each graph component has a common projector, so the readout sums the projectors weighted by the corresponding component trace divided by the component size.")),
            Paragraph(Text("The rate "), Math(Rate),
                Text(" is Lean's subunitSingularValue, the square root of the largest Gram eigenvalue strictly below one, with zero for an empty list. "),
                Math(Call("Centered", Overlap, F.Id("x"))),
                Text(" means that the real vector has zero coordinates along all unit Gram modes in an orthonormal eigenbasis. The squared Euclidean norm is Lean's energy, and IsLeast asserts membership and minimality in the displayed set.")),
            Item("pair_readout_power", "Pair powers at the second-basis endpoint",
                For(U, Matrices, For(X, Matrices, For(N, Nat,
                    Equal(PairAt(Add(N, D(1)), X),
                        Multiply(Multiply(Adjoint(U), Call("Diag", Multiply(Overlap,
                            Multiply(new Formula.Power(Gram, N), Call("diag", X))))), U))))),
                "The first pinching extracts the diagonal. Each completed return contributes a Gram factor. "
                + "The final overlap gives second-basis weights, and the diagonal is expressed back in first-basis coordinates. The identity holds for arbitrary complex U."),
            Item("first_basis_return", "Return powers in first-basis coordinates",
                For(U, Matrices, For(X, Matrices, For(N, Nat,
                    Equal(Call("diag", PairAt(N, X)), Multiply(new Formula.Power(Gram, N), Call("diag", X)))))),
                "Taking the first-basis diagonal completes the final Gram factor at positive times. "
                + "At zero time the Gram power acts as the identity. The identity holds for arbitrary complex U."),
            Item("pair_fixed_iff", "Fixed operators have one coefficient per component",
                ForUnitary(For(X, Matrices, FixedFormula())),
                "A fixed operator has a diagonal fixed by the Gram matrix. Expanding the rowwise squared deviations of its real and imaginary parts gives equality along positive edges and hence along paths. "
                + "Conversely, the two diagonals intertwine with U when they share a coefficient on each positive edge."),
            Item("component_balance", "Every component is balanced",
                ForUnitary(For(A, Vertices, Equal(Cardinality(Columns(A)), Cardinality(Rows(A))))),
                "Sum the overlap entries in a component first by rows and then by columns. "
                + "Every row and column within the component has its full mass there."),
            Item("component_readout_unique", "Uniform component averages preserve the component masses",
                ForUnitary(For(X, Matrices, For(Y, Matrices,
                    IffTo(Equal(Y, Projection(X)), And(Equal(Apply(T(), Y), Y), For(I, Index,
                        Equal(Mass(ColumnVertex(), Y), Mass(ColumnVertex(), X)))))))),
                "Each diagonal coefficient is the corresponding component mass divided by the number of its first-basis labels. "
                + "This is the unique fixed operator with those masses."),
            Item("sharp_coordinate_rates", "Sharp rates after removing every unit mode",
                ForUnitary(For(N, Nat, CoordinateRates())),
                "At positive time r = n + 1, the two squared rates have exponents 4r − 2 at the second-basis endpoint and 4r after the final first-basis readout. "
                + "Their square roots have exponents 2r − 1 and 2r, respectively. "
                + "An eigenvector for the largest positive subunit eigenvalue realizes the estimate. "
                + "Kayalar and Weinert give the general two-projection norm formula in Error bounds for the method of alternating projections (DOI 10.1007/BF02551235)."),
            Item("component_projector_coordinates", "Component projectors are common to both bases",
                ForUnitary(For(A, Vertices, For(X, Matrices,
                    And(Equal(Multiply(Multiply(U, Projector(A)), Adjoint(U)),
                            Call("Diag", new Formula.Subscript(D(1), Rows(A)))),
                        Equal(Call("Tr", Multiply(Projector(A), X)), Mass(A, X)))))),
                "The indicator diagonal in the first basis transports under conjugation by U "
                + "to the indicator diagonal of the second-basis row set. Its trace pairing gives the component mass."),
            Item("component_mass_invariant", "Every pair preserves component traces",
                ForUnitary(For(X, Matrices, For(A, Vertices, For(N, Nat,
                    Equal(Mass(A, PairAt(N, X)), Mass(A, X)))))),
                "In each basis the projector is diagonal. Its trace pairing is unchanged when that basis's pinching discards off-diagonal entries."),
            Item("component_readout_orthogonal", "The residual is Hilbert–Schmidt orthogonal to the fixed space",
                ForUnitary(For(X, Matrices, For(Y, Matrices, ImpliesTo(Equal(Apply(T(), Y), Y),
                    Equal(Call("Tr", Multiply(Adjoint(Y), Subtract(X, Projection(X)))), D(0)))))),
                "A fixed matrix is diagonal and constant on each component. Its Hilbert–Schmidt pairing with the centered input is a sum of residual component masses, all of which vanish."))));

    private static Formula FixedFormula()
    {
        var b = F.Id("b");
        var f = F.Id("f");
        return IffTo(Equal(Apply(T(), X), X),
            ExistsIn(f, new Formula.TypeArrow(Vertices, Complex),
                And(For(A, Vertices, For(b, Vertices, ImpliesTo(Seq(A, Sp, Sim, Sp, b),
                        Equal(Apply(f, A), Apply(f, b))))),
                    Equal(X, Call("Diag", Seq(I, Sp, Mapsto, Sp, Apply(f, ColumnVertex())))))));
    }

    private static Formula CoordinateRates()
    {
        var x = F.Id("x");
        var c = F.Id("c");
        var subunit = And(Le(D(0), Rate), Less(Rate, D(1)));
        return And(subunit, And(
            BestRate(Multiply(Overlap, Multiply(new Formula.Power(Gram, N), x)),
                Add(Multiply(D(4), N), D(2))),
            BestRate(Multiply(new Formula.Power(Gram, Add(N, D(1))), x),
                Multiply(D(4), Add(N, D(1))))));

        Formula BestRate(Formula output, Formula exponent) =>
            Call("IsLeast", Seq(OpenBrace, Member(c, Real), Sp, Mid, Sp,
                    And(Le(D(0), c), For(x, new Formula.Power(Real, Index),
                        ImpliesTo(Call("Centered", Overlap, x), Le(SquareNorm(output), Multiply(c, SquareNorm(x)))))),
                    CloseBrace),
                new Formula.Power(Rate, exponent));
    }

    private static DocumentBlock Item(string name, string title, Formula formula, string proof) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.FromAuthor(Disp(FiniteLabels(formula))),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    private static Formula FiniteLabels(Formula body) =>
        Seq(Forall, Sp, Index, Colon, Sp, Mathrm, Grp(F.Id("Type")),
            Sp, OpenBracket, Call("Fintype", Index), CloseBracket,
            Sp, OpenBracket, Call("DecidableEq", Index), CloseBracket, Comma, Sp, body);
    private static Formula ForUnitary(Formula body) => For(U, Call("U", Index), body);
    private static Formula For(Formula variable, Formula domain, Formula body) =>
        Seq(Forall, Sp, Member(variable, domain), Comma, Sp, body);
    private static Formula ExistsIn(Formula variable, Formula domain, Formula body) =>
        Seq(Exists, Sp, Member(variable, domain), Comma, Sp, body);
    private static Formula Member(Formula item, Formula set) => new Formula.Relation(item, FormulaRelationOperator.MemberOf, set);
    private static Formula Less(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Group(a), FormulaLogicOperator.And, Group(b));
    private static Formula IffTo(Formula a, Formula b) => new Formula.Logic(Group(a), FormulaLogicOperator.Iff, Group(b));
    private static Formula ImpliesTo(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Group(Formula formula) => Seq(Open, formula, Close);
    private static Formula Apply(Formula function, Formula value) => Seq(function, Open, value, Close);
    private static Formula SecondPinching() => new Formula.Subscript(F.Id("F"), U);
    private static Formula T() => new Formula.Subscript(F.Id("T"), U);
    private static Formula PairAt(Formula time, Formula input) => Apply(Seq(T(), Caret, Grp(time)), input);
    private static Formula Projection(Formula input) => Apply(new Formula.Subscript(Pi, U), input);
    private static Formula Adjoint(Formula matrix) => new Formula.Power(matrix, Star);
    private static Formula Columns(Formula vertex) => new Formula.Subscript(Index, vertex);
    private static Formula Rows(Formula vertex) => new Formula.Subscript(F.Id("J"), vertex);
    private static Formula Projector(Formula vertex) => new Formula.Subscript(F.Id("P"), vertex);
    private static Formula ColumnVertex() => new Formula.Subscript(I, Seq(Mathrm, Grp(F.Id("col"))));
    private static Formula Mass(Formula vertex, Formula input) => Apply(new Formula.Subscript(Mu, vertex), input);
    private static Formula Cardinality(Formula set) => new Formula.Absolute(set);
    private static Formula SquareNorm(Formula vector) => new Formula.Power(new Formula.Norm(vector), D(2));
}
