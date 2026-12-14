using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs;

internal sealed class FixedStateFourObservableSpecialCasesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/Designs/FixedStateFourObservableSpecialCases.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dimension four and the attained four-observable ranges at scalar and rank-one density states.",
        H("Fixed-State Four-Observable Special Cases"),
        Blocks(
            Paragraph(Text("Let I be the finite linearly ordered matrix index set and F the four "
                + "indices in the frame domain. Density(I) consists of positive semidefinite "
                + "trace-one matrices and Mat(I,C) consists of complex square matrices on I. "
                + "G and W are the entrywise real and imaginary parts of the trace pairing "
                + "Tr(ρ(A−Tr(ρA)Id)(B−Tr(ρB)Id)) of two family members A and B. "
                + "G > 0 means positive definiteness.")),
            Paragraph(Text("Write n for the cardinality of I and r for the rank of the state "
                + "matrix. The formula for the covariance quotient dimension is evaluated in "
                + "the natural numbers.")),
            Result("quotient-dimension-four-iff", "quotient_dimension_four_iff",
                "The four-dimensional quotient",
                Disp(Seq(State, Sp, Id("r"), Open, D(2), Id("n"), Minus, Id("r"), Close,
                    Minus, D(1), Eq, D(4), Leftrightarrow, Sp,
                    Id("r"), Eq, D(1), Land, Sp, Id("n"), Eq, D(3))),
                "The real covariance quotient has dimension four exactly when the density "
                + "matrix has rank one and its size is three. With rank r and size d, "
                + "dimension four gives r(2d−r)=5 and r≤d. These imply r≤2, and rank two "
                + "would make the product even."),
            Result("maximally-mixed-four-observable-range", "maximally_mixed_four_observable_range",
                "The maximally mixed range",
                ScalarRange(),
                "For the density matrix I/d, the attainable ratio set is empty for d below "
                + "three and is the singleton {0} for d at least three. All live pairs "
                + "have zero speed, and the quotient dimension is d²−1."),
            Result("pure-four-observable-range", "pure_four_observable_range",
                "The pure-state range",
                PureRange(),
                "For a density matrix of rank one, the attainable ratio set is empty for "
                + "d below three, is {1} for d equal to three, and is [0,1] for d above "
                + "three. Each live pair connects the unique positive eigenvalue to a "
                + "zero eigenvalue and has speed one. The quotient dimension is 2d−2."))));

    private static Formula Id(string name) => F.Id(name);
    private static Formula Field(string name) => Seq(Mathbb, Grp(Id(name)));
    private static Formula Index => Id("I");
    private static Formula Four => Id("F");
    private static Formula MatrixType => Call("Mat", Index, Field("C"));
    private static Formula State => Seq(Forall, Sp, Rho, InMacro, Sp, Call("Density", Index), Comma);
    private static Formula Quadruple() => Seq(Id("A"), Colon, Four, To, Sp, MatrixType);

    private static Formula HermitianFamily() => Seq(Open, Forall, Sp, Id("k"), InMacro, Sp, Four,
        Comma, Sp, Call("Hermitian", Call("A", Id("k"))), Close);

    private static Formula PositiveCovariance() => Seq(Call("G", Rho, Id("A")), Gt, D(0));

    private static Formula Ratio() => new Formula.Fraction(
        Call("det", Call("W", Rho, Id("A"))), Call("det", Call("G", Rho, Id("A"))));

    private static Formula Ratios() => Seq(OpenBrace, Id("t"), InMacro, Sp, Field("R"), Mid, Sp,
        Exists, Sp, Quadruple(), Comma, Sp, HermitianFamily(), Land, Sp, PositiveCovariance(),
        Land, Sp, Ratio(), Eq, Id("t"), CloseBrace);

    private static Formula ScalarRange() => Disp(new Formula.Aligned([
        State,
        Seq(Rho, Eq, new Formula.Fraction(D(1), Id("n")), Id("Id"), Implies),
        Seq(Ratios(), Eq, Begin, Grp(Id("cases")),
            Emptyset, Amp, Id("n"), Lt, D(3), RowBreak,
            OpenBrace, D(0), CloseBrace, Amp, Id("n"), Ge, Sp, D(3), End, Grp(Id("cases"))),
    ]));

    private static Formula PureRange() => Disp(new Formula.Aligned([
        State,
        Seq(Call("rank", Rho), Eq, D(1), Implies),
        Seq(Ratios(), Eq, Begin, Grp(Id("cases")),
            Emptyset, Amp, Id("n"), Lt, D(3), RowBreak,
            OpenBrace, D(1), CloseBrace, Amp, Id("n"), Eq, D(3), RowBreak,
            Grp(), OpenBracket, D(0), Comma, D(1), CloseBracket, Amp, Id("n"), Gt, D(3), End, Grp(Id("cases"))),
    ]));

    private static DocumentBlock.Describe Result(string id, string name, string heading, Formula formula,
        string explanation) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(heading),
        StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}
