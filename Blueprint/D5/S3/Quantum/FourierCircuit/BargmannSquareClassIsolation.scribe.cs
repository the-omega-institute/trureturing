using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class BargmannSquareClassIsolationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact algebra of cyclic Bargmann flip factors.",
        H("Exact algebra of cyclic Bargmann flip factors"),
        Blocks(
            Describe.Lean(DescribeId.Create("cyclicPairEqualBorn"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannSquareClassIsolation.cyclicPairEqualBorn"),
                H("Double-flip cyclic coordinates recover the ordered Born profile"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let H(x,y,z)=(xz−xy−yz)/2. Suppose two triples over a field of characteristic zero have the same nonzero sum, the first triple has three nonzero entries, and the three cyclic H coordinates of the respective triples satisfy the displayed common cross-proportionality with nonzero second scaling. The ordered entries agree. The argument adds pairs of H coordinates to recover all pairwise products, then uses the common sum. This scalar result supplies the actual complex cyclic closure consumer."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("evenFlipsForcePure"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannSquareClassIsolation.evenFlipsForcePure"),
                H("Three compatible even flip patterns force real parts to vanish"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For three nonzero imaginary-coordinate factors a,b,c, the three pair cancellation equations hb+ja=hc+la=jc+lb=0 imply h=j=l=0."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fourierFlatClosure"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannSquareClassIsolation.fourierFlatClosure"),
                H("Three equal Fourier expressions force the two nonconstant coefficients to vanish"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Over a characteristic-zero field, let w satisfy w²+w+1=0 with w nonzero and w≠1. If the three scalar expressions A+C+D, A+wC+w²D, and A+w²C+wD equal T, then C=D=0 and A=T. This is the scalar Fourier coefficient identity."))), DescribeRole.Theorem))));
}
