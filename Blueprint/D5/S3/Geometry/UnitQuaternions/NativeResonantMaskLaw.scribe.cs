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
            Paragraph(Text("Compare the two specified wrong i and j half-turns in the global bit frame of the four-event calibration. Each chart may fit its own duration measure. The four readings are the integrated weights of the three one-bit events and the integrated XOR event weight for the first two reported bits. The rates a,b,c are positive, both measures have integrable second powers, the second measure has an integrable first power, and the first measure has nonzero mean.")),
            Describe.Lean(DescribeId.Create("native-resonant-mask-law"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/NativeResonantMaskLaw.native_resonant_mask_law"),
                H("A coincidence leaves exactly a third-moment difference in the full native masks"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("resonantLaw"),Open,F.Id("e"),Comma,Sp,F.Id("observation"),Open,F.Id("e"),Close,Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The four readings coincide exactly when the means agree at m, the second moments agree at s, (a+b)s=m, and either a=b or c=a+b. The measured XOR first recovers the mean, the third single-bit reading compares the second moments, and the two remaining singles give the rate alternatives.")),
                    Paragraph(Text("Suppose further that the measures are probability measures with integrable third powers. Expanding each of the eight inverse-chart product weights under its own duration integral shows that, at a four-reading coincidence, each signed mask gap has magnitude abc times the absolute third-moment difference. For the mass on chart i minus that on chart j, odd masks carry abc times the signed cubic-moment difference and even masks carry its negative. Half the sum of the eight absolute differences gives total variation 4abc times the absolute third-moment difference. For a conditional Bernoulli interpretation at every sampled duration, ax, bx and cx must belong to the unit interval almost surely under each law. Integration can also produce a probability vector from some signed conditional weights.")),
                    Paragraph(Text("Write A=a+b and let m be the common mean at a collision. The first measure has an integrable first power because its Bochner integral m is nonzero. With s the common second moment, m=As is positive. The joint weight of the first two reported bits both being one is the sum of cells 110 and 111. It equals half the sum of their two one-bit readings minus half their XOR reading, giving (A−c)m/2 in either chart. If both integrated mask vectors are nonnegative, c>A is impossible. At c=A these two cells are zero in both charts. The signed residual at 111 then forces the cubic gap to vanish, so the charts agree on all eight masks.")),
                    Paragraph(Text("For conditionally valid Bernoulli masks let U=1/max(a,b,c). Both duration laws are supported on [0,U]. The shared moment constraint is E[X(1-AX)]=0. At c=A the integrand is nonnegative and the laws are supported on the two endpoints 0 and 1/A. Their common mean fixes the weights, so all eight masks agree. At c>A, the integrand is at least (1-A/c)X, which rules out a collision with nonzero mean.")),
                    Paragraph(Text("Among pairs with nonnegative integrated mask vectors, positive total variation at a collision with nonzero mean is therefore possible only if a=b and c<A. These conditions suffice even for conditionally valid Bernoulli masks. In this case U>1/A. Choose 0<u<1/A<v<U and mix u and v with positive weights so the expectation of X(1-AX) vanishes. If m is its mean, the variance identity gives 0<m<1/A. The law on 0 and 1/A with mass Am at 1/A has the same first and second moments. Subtracting its cubic moment from the first gives E[X(X-1/A)²]>0, producing strictly positive total variation."))),
                DescribeRole.Theorem))));
}
