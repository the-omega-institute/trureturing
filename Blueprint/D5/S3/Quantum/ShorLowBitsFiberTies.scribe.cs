using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum;

internal sealed class ShorLowBitsFiberTiesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The extreme conditional low-bit gaps of the modular-input Shor circuit",
        H("Extremal conditional low-bit gaps in Shor order finding"),
        Blocks(
            Paragraph(Text("Run the modular operator on the computational basis state at label one. "
                + "Let r be the multiplicative order of the base, and let Q be two to the sum of the retained width b "
                + "and the discarded width t. The low bits specify a residue s below two to the power b. "
                + "At a target orbit point, the conditional probability for s is the joint probability summed "
                + "over all counting labels with residue s, divided by the probability of that target orbit point.")),
            Describe.Lean(
                DescribeId.Create("conditional-low-bit-gap"),
                DeclarationHandle.Create("D5/S3/Quantum/ShorLowBitsFiberTies.shor_lowBits_adjacentFiber_absoluteTie"),
                H("Maximum absolute gap and its equality residues"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/HilbertOperators/aicyberg2026shor")),
                Blocks(
                    Paragraph(Text("Take m as the quotient of Q by r. The theorem assumes m is positive. "
                        + "An orbit index a below the remainder of Q modulo r has m plus one input labels, "
                        + "and an orbit index z at or above the remainder has m. Both indices lie in Fin r. "
                        + "The gap is the conditional probability for the first orbit point minus that for the second.")),
                    Paragraph(Text("Write h for two to the power t and g for the greatest common divisor of h and r. "
                        + "The first surviving lag is d equal to h divided by g, and N equal to m divided by d "
                        + "is the number of surviving harmonics. The reduced denominator D is two to the power b "
                        + "divided by its greatest common divisor with r divided by g. The divisions defining "
                        + "m, d, N and D are natural-number divisions.")),
                    Paragraph(Text("The actual controlled powers place the input on the orbit at the counting label "
                        + "modulo r. For a fixed target orbit point the inverse Fourier transform acts on that "
                        + "arithmetic progression. Its normalization follows from inverse Fourier norm preservation, "
                        + "giving target probability equal to the progression length divided by Q.")),
                    Paragraph(Text("Summing over the discarded bits cancels every lag except multiples of d. "
                        + "Subtracting the two normalized progression powers leaves a cosine sum with positive "
                        + "coefficients. Its absolute value is at most its value at zero. For a nonempty sum, "
                        + "equality forces every surviving cosine to have one common extreme sign. A negative sign "
                        + "at the first harmonic gives a positive sign at the second, so negative equality "
                        + "requires exactly one harmonic. Full turns give residue zero modulo D. With an even "
                        + "reduced denominator, the half turn gives residue D divided by two modulo D."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var s = X("s");
        var gap = new Formula.Absolute(C("gap", s));
        var zeroGap = C("gap", Num(0));
        var d = X("D");
        var n = X("N");
        var m = X("m");
        var zero = Num(0);
        var one = Num(1);
        var remainder = C("mod", s, d);
        var ties = Logic(Eq(n, zero), FormulaLogicOperator.Or,
            Logic(Eq(remainder, zero), FormulaLogicOperator.Or,
                Logic(Eq(n, one), FormulaLogicOperator.And, Eq(remainder, new Formula.Fraction(d, Num(2))))));
        var qrem = C("mod", X("Q"), X("r"));
        var premise = Logic(Rel(zero, FormulaRelationOperator.LessThan, m), FormulaLogicOperator.And,
            Logic(Rel(C("val", X("a")), FormulaRelationOperator.LessThan, qrem), FormulaLogicOperator.And,
                Rel(qrem, FormulaRelationOperator.LessThanOrEqual, C("val", X("z")))));
        var conclusion = Logic(Rel(gap, FormulaRelationOperator.LessThanOrEqual, zeroGap), FormulaLogicOperator.And,
            Logic(Eq(gap, zeroGap), FormulaLogicOperator.Iff, ties));
        return All(Logic(premise, FormulaLogicOperator.Implies, conclusion),
            ("c", X("Parameters")), ("b", X("Nat")), ("t", X("Nat")),
            ("s", C("Fin", new Formula.Power(Num(2), X("b")))),
            ("a", C("Fin", X("r"))), ("z", C("Fin", X("r"))));
    }

    private static Formula X(string name) => DefinitionDsl.Id(name);
    private static Formula C(string name, params Formula[] arguments) => DefinitionDsl.Call(name, arguments);
    private static Formula Eq(Formula lhs, Formula rhs) => DefinitionDsl.Equal(lhs, rhs);
    private static Formula Logic(Formula lhs, FormulaLogicOperator op, Formula rhs) => new Formula.Logic(lhs, op, rhs);
    private static Formula Rel(Formula lhs, FormulaRelationOperator op, Formula rhs) => new Formula.Relation(lhs, op, rhs);

    private static Formula All(Formula body, params (string Name, Formula Type)[] binders)
    {
        for (var i = binders.Length - 1; i >= 0; i--)
            body = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(binders[i].Name),
                binders[i].Type, body);
        return body;
    }
}

