using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Decoherence;

internal sealed class AlternatingUnreadMeasurementSpectralCasesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.";

    private static readonly Formula Index = F.Id("I");
    private static readonly Formula U = F.Id("U");
    private static readonly Formula X = F.Id("X");
    private static readonly Formula I = F.Id("i");
    private static readonly Formula J = F.Id("j");
    private static readonly Formula N = F.Id("n");
    private static readonly Formula C = F.Id("c");
    private static readonly Formula R = F.Id("r");
    private static readonly Formula Matrices = MatrixSpace(Index);
    private static readonly Formula FinTwo = Call("Fin", D(2));
    private static readonly Formula Real = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Overlap = Apply(F.Id("B"), U);
    private static readonly Formula ComponentCount = Apply(F.Id("k"), U);
    private static readonly Formula Eigenvalue = Apply(new Formula.Subscript(LambdaLower, I), U);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Unit-mode counts, overlap rank and special cases of the alternating measurement return.",
        H("Spectral Cases of Alternating Unread Measurements"),
        Blocks(
            Paragraph(Text("For a finite label type "), Math(Index), Text(", "), Math(Matrices),
                Text(" is its complex matrix space and "), Math(Call("U", Index)), Text(" its unitary group. The real matrix "),
                Math(Overlap), Text(" has the first-basis columns and second-basis rows of the squared entry magnitudes of "),
                Math(U), Text(". The Gram matrix "), Math(Multiply(new Formula.Power(Overlap, Seq(Mathrm, Grp(F.Id("T")))), Overlap)),
                Text(" has eigenvalues "), Math(Eigenvalue), Text(" counted with multiplicity. "),
                Math(ComponentCount), Text(" counts the distinct column sets of the bipartite positive-support components. For unitary U, every component has a column. "),
                Math(Call("Flat", Overlap)), Text(" is Lean's FlatComponents. The entries are the reciprocal of the number of columns throughout each full component block and zero across blocks.")),
            Paragraph(Text("The rate "), Math(Rate(U)), Text(" is the largest singular value below one, or zero for an empty list. The pair map "),
                Math(new Formula.Subscript(F.Id("T"), U)), Text(" applies the first pinching and then the second. Its powers denote iteration. "),
                Math(F.Id("E")), Text(" reads out the first-basis diagonal as a matrix, and "),
                Math(Projection(X)), Text(" distributes each component's trace mass uniformly over its first-basis labels."),
                Text(" Lean's hsSquare is the squared Hilbert–Schmidt norm "),
                Math(Equal(HsSquared(X),
                    Apply(Re, Call("Tr", Multiply(new Formula.Power(X, Star), X))))),
                Text(". IsLeast asserts membership and minimality in the displayed set.")),
            Paragraph(Text("The rotation "), Math(Rotation()), Text(" is the complex matrix whose real rows are "),
                Math(Seq(Open, Call("cos", Theta), Comma, Sp, new Formula.Negate(Call("sin", Theta)), Close)),
                Text(" and "), Math(Seq(Open, Call("sin", Theta), Comma, Sp, Call("cos", Theta), Close)),
                Text(". Its label type is "), Math(FinTwo), Text(".")),
            Item("unit_singular_multiplicity", "Each component contributes one unit singular value",
                ForUnitary(Equal(new Formula.Absolute(Seq(OpenBrace, Member(I, Index), Sp, Mid, Sp,
                    Equal(Eigenvalue, D(1)), CloseBrace)), ComponentCount)),
                "The first-basis averaging matrix fixes the unit eigenvectors of the Gram matrix and kills all the others. "
                + "Its trace counts the unit modes and also counts the components because each component contributes one."),
            Item("rank_iff_flat", "The overlap rank equals the component count exactly for flat blocks",
                ForUnitary(IffTo(Equal(Call("rank", Overlap), ComponentCount), Call("Flat", Overlap))),
                "The Gram matrix has the same rank as the overlap. Equality with the component count means its only nonzero eigenvalues are unit ones."),
            Item("sharp_first_basis_return", "The physical first-basis return has the sharp return rate",
                ForUnitary(For(N, Nat, SharpReturn())),
                "Apply the full Gram power to the real and imaginary parts of the centered input diagonal. "
                + "The extra first-basis pinching gives the squared factor with exponent 4(n + 1), measured relative to the squared initial residual."),
            Item("plane_rotation_rate", "The centered rotation rate is the absolute double-angle cosine",
                For(Theta, Real, ImpliesTo(
                    And(NotEqual(Call("cos", Theta), D(0)), NotEqual(Call("sin", Theta), D(0))),
                    And(Member(Rotation(), Call("U", FinTwo)),
                        Equal(Rate(Rotation()), new Formula.Absolute(Call("cos", Multiply(D(2), Theta))))))),
                "When both sine and cosine are nonzero, the overlap is connected. The Gram trace and the single unit eigenvalue leave the squared double-angle cosine as the remaining eigenvalue."),
            Item("no_uniform_two_label_rate", "Two labels already allow arbitrarily slow rates",
                For(R, Real, ImpliesTo(Less(R, D(1)), ExistsIn(U, MatrixSpace(FinTwo),
                    And(Member(U, Call("U", FinTwo)), And(For(I, FinTwo, For(J, FinTwo,
                        Less(D(0), new Formula.Subscript(Overlap, Seq(J, I))))), Less(R, Rate(U))))))),
                "Positive rotation angles tending to zero keep every overlap entry positive and make the centered singular value approach one."),
            Paragraph(Text("Independent relabeling permutes the rows and columns of the overlap. In the first-basis return, the row permutation cancels in the Gram product and the column permutation acts on both Gram indices. "
                + "A fully uniform overlap in positive dimension gives the scalar matrix with coefficient equal to the input trace divided by the dimension. "
                + "A singleton alongside a two-dimensional Hadamard block gives two unit singular values and reaches the component readout in one pair. "
                + "The singleton retains its input diagonal entry, and each Hadamard label receives half the sum of its component's two input diagonal entries.")))));

    private static Formula SharpReturn()
    {
        var time = Add(N, D(1));
        var pair = Apply(Seq(new Formula.Subscript(F.Id("T"), U), Caret, Grp(time)), X);
        var error = HsSquared(Subtract(Apply(F.Id("E"), pair), Projection(X)));
        var initial = HsSquared(Subtract(X, Projection(X)));
        return Call("IsLeast", Seq(OpenBrace, Member(C, Real), Sp, Mid, Sp,
                And(Le(D(0), C), For(X, Matrices, Le(error, Multiply(C, initial)))), CloseBrace),
            new Formula.Power(Rate(U), Multiply(D(4), time)));
    }

    private static DocumentBlock Item(string name, string title, Formula formula, string proof) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    private static Formula ForUnitary(Formula body) =>
        Seq(Forall, Sp, Index, Colon, Sp, Mathrm, Grp(F.Id("Type")),
            Sp, OpenBracket, Call("Fintype", Index), CloseBracket,
            Sp, OpenBracket, Call("DecidableEq", Index), CloseBracket, Comma, Sp,
            For(U, Call("U", Index), body));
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
    private static Formula MatrixSpace(Formula labels) => new Formula.Subscript(F.Id("M"), labels);
    private static Formula Rate(Formula matrix) => Apply(F.Id("s"), matrix);
    private static Formula Rotation() => Apply(F.Id("Q"), Theta);
    private static Formula Projection(Formula input) => Apply(new Formula.Subscript(Pi, U), input);
    private static Formula HsSquared(Formula matrix) =>
        Seq(new Formula.Subscript(new Formula.Norm(matrix), Seq(Mathrm, Grp(F.Id("HS")))), Caret, Grp(D(2)));
}
