using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic;

internal sealed class ShiftedJacobiDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/ShiftedJacobi.";
    private static readonly LibraryNoteRef Dlmf = LibraryNoteRef.Create("D5/L/Analysis/nist2010dlmfjacobi");
    private const string ReviewedProof = "https://github.com/the-omega-institute/"
        + "trureturing-books/issues/10415#issuecomment-7689263029";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The shifted Jacobi polynomial for the weight q^a on the unit interval.",
        H("Shifted Jacobi coefficients and endpoints"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("shifted-jacobi-coefficient"),
                DeclarationHandle.Create(Prefix + "coeff_shiftedJacobi"),
                H("The coefficient of every monomial"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Dlmf),
                Blocks(Paragraph(Text(
                    "For natural degree ell, weight exponent a and index i, the coefficient of q^i "
                    + "in Q is (-1)^i times choose(ell,i) times choose(ell+a+i,ell). In "
                    + "particular, Q(0)=choose(ell+a,ell) and the leading coefficient is "
                    + "(-1)^ell times choose(2ell+a,ell). At a=0 the definition reduces "
                    + "to Mathlib's shifted Legendre polynomial."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shifted-jacobi-rodrigues"),
                DeclarationHandle.Create(Prefix + "shiftedJacobi_rodrigues"),
                H("Polynomial Rodrigues identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Dlmf),
                Blocks(Paragraph(Text(
                    "The ell-th polynomial derivative of q^(ell+a)(1-q)^ell equals "
                    + "ell! times q^a Q. The equality holds over the integers for every natural "
                    + "ell and a. It gives the Rodrigues normalization in the coordinate "
                    + "q=(1-x)/2, including the endpoint q=0. "
                    + "[Reviewed weighted Jacobi calculation](" + ReviewedProof + ")."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shifted-jacobi-endpoint-one"),
                DeclarationHandle.Create(Prefix + "shiftedJacobi_eval_one"),
                H("Endpoint value at one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Dlmf),
                Blocks(Paragraph(Text(
                    "For every natural ell and a, Q(1)=(-1)^ell. Reflect the Rodrigues "
                    + "primitive at one and read its coefficient of degree ell at zero."))),
                DescribeRole.Theorem))));
}
