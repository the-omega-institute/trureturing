using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class CommonDivisorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/CompleteGraphProducts/CommonDivisor";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common prime in the shifted orders excludes unit circle roots for sorted triples.",
        H("Monic reciprocal reduction and the common divisor case"),
        Blocks(
            Paragraph(Text("A unit-circle root of a monic integral polynomial also vanishes on its reciprocal by "
                + "complex conjugation. The root's monic integral minimal polynomial divides both and "
                + "preserves positive degree after reduction. Coprimality after reduction rules out that root.")),
            Paragraph(Text("If a prime divides the three shifted orders, the integral numerator reduces to a monomial "
                + "and the reciprocal reduces to one. This unit-circle exclusion is the three-factor specialization "
                + "of Lemma 5.11 of Meagher, Monterde and Nguyen. Their Theorem 5.12 applies the lemma "
                + "to connected, integral, walk-regular graphs whose non-valency eigenvalue multiplicities "
                + "share a divisor greater than one. Corollary 5.13 gives the common-gcd family of direct "
                + "products of complete graphs.")),
            Paragraph(Text("In the formulas, K gives a complete graph of the indicated order, Direct and Box give graph "
                + "products, A gives a diagonal adjacency return amplitude, and S gives vertex sedentariness. "
                + "E(t,x) is exp(itx). P and L denote the shifted polynomial and unshifted Laurent numerator. "
                + "Eval is polynomial evaluation, Rev is reversal, Red is reduction modulo 65537, and "
                + "Exceptional is the specified residual domain.")),
            Describe.Lean(
                DescribeId.Create("triple-laurent-nonzero-of-common-gcd"),
                DeclarationHandle.Create(Module + ".triple_laurent_nonzero_of_common_gcd"),
                H("Triple laurent nonzero of common gcd"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Forall, F.Sp, F.Seq(F.Id("a"), F.Comma, F.Sp, F.Id("b"), F.Comma, F.Sp, F.Id("c")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Comma, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(F.Seq(F.Open, F.Seq(F.D(2), F.Sp, F.Le, F.Sp, F.Id("a")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.Id("a"), F.Sp, F.Le, F.Sp, F.Id("b")), F.Close), F.Sp, F.Land, F.Sp, F.Seq(F.Open, F.Seq(F.Id("b"), F.Sp, F.Le, F.Sp, F.Id("c")), F.Close)), F.Close), F.Sp, F.Rightarrow, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(new Formula.FunctionCall(FormulaIdentifier.Create("gcd"), [F.Id("a"), F.Id("b"), F.Id("c")]), F.Sp, F.Neq, F.Sp, F.D(1)), F.Close), F.Sp, F.Rightarrow, F.Sp, F.Seq(F.Forall, F.Sp, F.Seq(F.Id("z")), F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("C"))), F.Comma, F.Sp, F.Seq(F.Seq(F.Open, F.Seq(new Formula.Norm(F.Id("z")), F.Sp, F.Eq, F.Sp, F.D(1)), F.Close), F.Sp, F.Rightarrow, F.Sp, F.Seq(new Formula.FunctionCall(FormulaIdentifier.Create("L"), [F.Id("a"), F.Id("b"), F.Id("c"), F.Id("z")]), F.Sp, F.Neq, F.Sp, F.D(0))))))))),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("The statement uses the graph and parameter conventions above."))),
                DescribeRole.Theorem))));

}
