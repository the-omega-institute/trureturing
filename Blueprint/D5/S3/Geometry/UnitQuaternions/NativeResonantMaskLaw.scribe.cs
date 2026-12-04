using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class NativeResonantMaskLawDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When do the four native readings agree, and what information do the eight masks retain?",
        H("Two rate resonances control collisions of the four readings"),
        Blocks(
            Paragraph(Text("Compare the two specified wrong i and j half-turns in the global bit frame of the four-event calibration. Each chart may fit its own duration measure. The readings are the three one-bit marginals and the probability that the first two reported bits differ. The rates a,b,c are positive, both measures have integrable first and second powers, and the first measure has nonzero mean.")),
            Describe.Lean(DescribeId.Create("native-resonant-mask-law"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/NativeResonantMaskLaw.native_resonant_mask_law"),
                H("A coincidence leaves exactly a third-moment difference in the full native masks"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("resonantLaw"),Open,F.Id("e"),Comma,Sp,F.Id("observation"),Open,F.Id("e"),Close,Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The four readings coincide exactly when the means agree at m, the second moments agree at s, (a+b)s=m, and either a=b or c=a+b. The measured XOR first recovers the mean, the third single-bit reading compares the second moments, and the two remaining singles give the rate alternatives.")),
                    Paragraph(Text("Suppose further that the measures are probability measures with integrable third powers. Expanding each of the eight inverse-chart product weights under its own duration integral shows that, at a four-reading coincidence, each signed mask gap has magnitude abc times the absolute third-moment difference. Its sign alternates with the mask parity. Half the sum of the eight absolute differences gives total variation 4abc times the absolute third-moment difference. A probability interpretation of the mask weights requires ax, bx and cx in the unit interval almost surely under both duration measures."))),
                DescribeRole.Theorem))));
}
