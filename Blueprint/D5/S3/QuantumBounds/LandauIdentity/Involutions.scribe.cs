using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.LandauIdentity;

internal sealed class InvolutionsDocument : IScribeDocumentDefinition
{
    private static Formula Trace(Formula argument) => F.Seq(
        F.Operatorname, F.Grp(F.Id("Tr")), F.Open, argument, F.Close);

    private static Formula Power(string basis, params Formula[] exponent) => F.Seq(
        F.Id(basis), F.Caret, F.Grp(exponent));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four finite complex matrix involutions satisfy the Landau square identity and an " +
        "even trace expansion in terms of the local commutators.",
        H("The Landau Identity and Even Trace Moments"),
        Blocks(
            Paragraph(Text("Let Alice and Bob each have two complex matrices on their own finite " +
                "index type with decidable equality. Write S for the CHSH combination with signs " +
                "plus, plus, plus, minus. Write C for minus the Kronecker product of the two " +
                "local commutators. Each of the four local matrices squares to its identity.")),
            Describe.Lean(
                DescribeId.Create("landau-square-of-matrix-involutions"),
                DeclarationHandle.Create("D5/S3/QuantumBounds/LandauIdentity/Involutions.landau_identity_of_sq_eq_one"),
                H("The CHSH square for arbitrary matrix involutions"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("S"), F.Caret, F.Grp(F.D(2)), F.Eq, F.D(4),
                    F.Id("I"), F.Plus, F.Id("C")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Expand the four-term square using the mixed-product rule " +
                    "for Kronecker products. Apply the four square-one equations. The diagonal " +
                    "contribution is four times the identity, and the surviving cross terms form C."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("even-chsh-trace-from-local-commutators"),
                DeclarationHandle.Create("D5/S3/QuantumBounds/LandauIdentity/Involutions.trace_even_pow_of_sq_eq_one"),
                H("Even CHSH trace moments factor through the local commutators"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    Trace(Power("S", F.D(2), F.Id("r"))), F.Eq,
                    F.Sum, F.Underscore, F.Grp(F.Id("j"), F.InMacro, F.Sp, F.Id("E"), F.Underscore, F.Grp(F.Id("r"))),
                    F.Operatorname, F.Grp(F.Id("choose")), F.Open, F.Id("r"), F.Comma, F.Id("j"), F.Close,
                    F.Thin, F.D(4), F.Caret, F.Grp(F.Id("r"), F.Minus, F.Id("j")),
                    F.Thin, Trace(Power("K", F.Id("j"))), F.Thin, Trace(Power("L", F.Id("j")))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(
                    "D5/L/BellInequalities/yinharrowhorodeckimarciniakrutkowski2017random")),
                Blocks(Paragraph(Text("The four square-one hypotheses remain in force. The order r " +
                    "is a natural number, E_r consists of the even indices from zero through r, " +
                    "and K and L are Alice's and Bob's local commutators. All traces are ordinary " +
                    "matrix traces. Apply the commuting binomial expansion to the square. " +
                    "Conjugation by Alice's first matrix reverses the sign of K, so its odd " +
                    "powers have zero trace. The trace of each surviving tensor power splits " +
                    "as the product of the local traces."))),
                DescribeRole.Theorem))));
}
