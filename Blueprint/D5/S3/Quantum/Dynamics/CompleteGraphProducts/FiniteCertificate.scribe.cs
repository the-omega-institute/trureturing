using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class FiniteCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/CompleteGraphProducts/FiniteCertificate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A kernel checked Bezout checker certifies modular coprimality in the residual triple range.",
        H("Exact reciprocal certificates for the 104 residual triples"),
        Blocks(
            Paragraph(Text("The certificate domain is every triple satisfying 2 ≤ a ≤ b ≤ c ≤ 59, 2abc ≤ (a + 1)(b + "
                + "1)(c + 1), and gcd(a,b,c) = 1. The checker certifies 104 pairs of shifted polynomials P and "
                + "Q = reverse(P), including the row at (2,3,59). Lean checks that the verified rows exhaust "
                + "the specified domain.")),
            Paragraph(Text("Each row supplies coefficient lists for U, V and W and the kernel checks UP + VQ = 1 + "
                + "65537W. The verifier checks integer evaluations at base 2^48 and bounds the coefficient "
                + "sums on both sides below that base. This rules out carries and proves the polynomial "
                + "identity. Reduction then yields Bézout coprimality, and the monic reciprocal reduction "
                + "lemma excludes a root at every complex phase of modulus one.")),
            Paragraph(Text("In the formulas, K gives a complete graph of the indicated order, Direct and Box give graph "
                + "products, A gives a diagonal adjacency return amplitude, and S gives vertex sedentariness. "
                + "E(t,x) is exp(itx). P and L denote the shifted polynomial and unshifted Laurent numerator. "
                + "Eval is polynomial evaluation, Rev is reversal, Red is reduction modulo 65537, and "
                + "Exceptional is the specified residual domain.")),
            Describe.Lean(
                DescribeId.Create("exceptional-triples-reciprocal-coprime-mod-65537"),
                DeclarationHandle.Create(Module + ".exceptional_triples_reciprocal_coprime_mod_65537"),
                H("Exceptional triples reciprocal coprime mod 65537"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Forall, F.Sp, F.Seq(F.Id("a"), F.Comma, F.Sp, F.Id("b"), F.Comma, F.Sp, F.Id("c")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Comma, F.Sp, F.Seq(F.Seq(F.Open, new Formula.FunctionCall(FormulaIdentifier.Create("Exceptional"), [F.Id("a"), F.Id("b"), F.Id("c")]), F.Close), F.Sp, F.Rightarrow, F.Sp, new Formula.FunctionCall(FormulaIdentifier.Create("Coprime"), [new Formula.FunctionCall(FormulaIdentifier.Create("Red"), [new Formula.FunctionCall(FormulaIdentifier.Create("P"), [F.Id("a"), F.Id("b"), F.Id("c")])]), new Formula.FunctionCall(FormulaIdentifier.Create("Red"), [new Formula.FunctionCall(FormulaIdentifier.Create("Rev"), [new Formula.FunctionCall(FormulaIdentifier.Create("P"), [F.Id("a"), F.Id("b"), F.Id("c")])])])]))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("The statement uses the graph and parameter conventions above."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exceptional-triples-laurent-nonzero"),
                DeclarationHandle.Create(Module + ".exceptional_triples_laurent_nonzero"),
                H("Exceptional triples laurent nonzero"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Forall, F.Sp, F.Seq(F.Id("a"), F.Comma, F.Sp, F.Id("b"), F.Comma, F.Sp, F.Id("c")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Comma, F.Sp, F.Seq(F.Seq(F.Open, new Formula.FunctionCall(FormulaIdentifier.Create("Exceptional"), [F.Id("a"), F.Id("b"), F.Id("c")]), F.Close), F.Sp, F.Rightarrow, F.Sp, F.Seq(F.Forall, F.Sp, F.Seq(F.Id("z")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("C"))), F.Comma, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(new Formula.Norm(F.Id("z")), F.Sp, F.Eq, F.Sp, F.D(1)), F.Close), F.Sp, F.Rightarrow, F.Sp, F.Seq(new Formula.FunctionCall(FormulaIdentifier.Create("L"), [F.Id("a"), F.Id("b"), F.Id("c"), F.Id("z")]), F.Sp, F.Neq, F.Sp, F.D(0)))))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("The statement uses the graph and parameter conventions above."))),
                DescribeRole.Theorem))));

}
