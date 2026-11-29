using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Schur;

internal sealed class RealPortProbeObstructionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Matrix/Schur/RealPortProbeObstruction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real quadratic probes of complex two-port responses can miss the residue rank.",
        H("Real probes and complex memory rank"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("admissible"), DeclarationHandle.Create(Prefix + "admissible"),
                H("Gram residue with a strict trace bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The residue is a complex Gram matrix of trace below one. A zero hidden block "
                    + "and zero visible block give a strict contraction by the coupling norm bound."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("reading"), DeclarationHandle.Create(Prefix + "reading"),
                H("Quadratic port reading"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At nonzero real frequency x the Schur response is the Gram residue divided by x."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Rank recovery from real probes"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The proposed rule would recover the residue rank from real quadratic probes "
                    + "at every real nonzero frequency."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("Real probes leave rank ambiguous"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The row (1,i)/4 and the two rows of the identity divided by four both give "
                    + "the reading (a squared plus b squared) divided by 16x for real a and b. "
                    + "The first residue has rank at most one by factorization. "
                    + "The second has nonzero determinant and therefore rank two."))),
                DescribeRole.Theorem))));
}
