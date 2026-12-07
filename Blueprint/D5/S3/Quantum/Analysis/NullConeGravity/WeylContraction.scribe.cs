using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class WeylContractionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A strictly contracting real Weyl axis excludes a regular invariant vector coefficient.",
        H("A contracting Weyl axis obstructs a regular invariant state"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("no-regular-weyl-contraction"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/WeylContraction.no_regular_weyl_contraction"),
                H("Invariance on one contracting axis forces nonregularity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take two real-parameter families of complex linear isometric equivalences and a unit vector. Each family is the identity at zero, the two families satisfy the Weyl commutator, and both vector coefficients are continuous at zero.")),
                    Paragraph(Text("Suppose the first coefficient is invariant when its argument is multiplied by a real scale of absolute value less than one. Iterating this scaling takes every argument to zero, including when the scale is negative or zero. Thus the first coefficient is one on its whole axis and every operator on that axis fixes the unit vector.")),
                    Paragraph(Text("For a nonzero argument on the second axis, choose an argument on the first axis that makes the product of the two arguments equal to pi. The Weyl commutator then forces the second coefficient to equal its negative. It vanishes away from zero, contradicting continuity and its unit value at zero.")),
                    Paragraph(Text("An inverted harmonic oscillator supplies such an axis for each nonzero discrete time step. Its contracting eigenvalue is strictly between zero and one."))),
                DescribeRole.Theorem)
        ), []));
}
